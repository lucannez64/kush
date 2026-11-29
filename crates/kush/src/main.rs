use kush::{
    Diagnostic, Span,
    ast::ItemKind,
    project::{self, Project},
};
use std::{
    env,
    ffi::OsString,
    fs,
    io::{self, Write},
    path::{Path, PathBuf},
    process::ExitCode,
};

const HELP: &str = "Kush 0.1.0\n\n\
Single files:\n\
  kush parse <file.kush> [--ast]\n\
  kush lex <file.kush>\n\
  kush resolve <file.kush>\n\
  kush check <file.kush>\n\
  kush build <file.kush> -o <executable> [--stats] [--link <archive>] [--link-lib <name>]\n\
  kush build <file.kush> --lib lib<name>.a [--release]   (static library + Rust bindings)\n\
  kush run <file.kush> [--stats] [-- <program args>...]\n\
  kush eval <file.kush> [--stats] [--fuel N] [-- <program args>...]\n\n\
Kernel exchange (docs/kernel-exchange.md):\n\
  kush core <file.kush>       print the checked logical environment and queries\n\
  kush kernel <file.kcore>    answer an exchange file with the Rust kernel\n\n\
Compiler IR (docs/mir-design.md):\n\
  kush mir <file.kush> [--stats]  print the control-flow-graph IR of each covered function\n\
  kush mir <file.kush> --release [--backend llvm]  the IR after a release build's loop passes\n\
  kush mir <file.kush> --check    the borrow checker's IR: loans, storage ends, suspension points\n\n\
Projects (Kush.toml):\n\
  kush new <directory> [--name <name>]\n\
  kush check [--manifest-path <Kush.toml>] [--locked]\n\
  kush build [--manifest-path <Kush.toml>] [-o <executable>] [--stats] [--locked] [--lib]\n\
  kush run [--manifest-path <Kush.toml>] [--stats] [--locked] [-- <program args>...]\n\
  kush test [--manifest-path <Kush.toml>] [FILTER] [--exact] [--list] [--nocapture] [--locked]\n\
  kush fuzz [--manifest-path <Kush.toml>] [FILTER] [--runs N] [--time SECONDS] [--seed N] [--jobs N] [--list] [--save] [--report] [--json] [--locked]\n\
  kush fmt [--check] [--manifest-path <Kush.toml>] [FILE...]\n\n\
Native adapters (Bridge.toml):\n\
  kush bindgen <Bridge.toml> [--check]\n\n\
Editors:\n\
  kush lsp\n\n\
Native optimization (build/run, files or projects):\n\
  --release           speed optimization + scalar callback inlining\n\
  --backend <cranelift|llvm>  code generator; llvm needs clang and builds slower, runs faster\n\
  --no-deferred-overflow  (llvm) panic at the overflowing operation, not after its chunk of iterations\n\
  --target-cpu <baseline|native>  use the build machine's CPU features\n\
  --opt-level <none|speed>  select backend optimization independently\n\
  --inline-scalars / --no-inline-scalars  control the restricted inliner\n\n\
  kush --help\n\
  kush --version\n\n\
Build/run use Cranelift on Linux x86-64 and require cc. Eval is the bounded reference interpreter.\n\
Check accepts mixed programs: total logical definitions are kernel-checked and erased before executable checking.\n\
--stats writes one 'allocation-stats:' line to stderr; program stdout and exit status are unchanged.\n\
Project commands search upward for Kush.toml. Arguments after '--' are forwarded unchanged to the program.\n\
Test targets declare tests with #[test]; see docs/projects.md. kush fmt normalizes layout. kush lint reports explicit drops that automatic cleanup makes redundant; --fix removes them.\n\
kush bindgen reads a strict Bridge.toml, writes generated Rust shims and a matching Kush module,\n\
and with --check reports drift without writing. It never overwrites files without the generated marker.\n";

fn output_error(e: io::Error) -> (u8, String) {
    (1, format!("cannot write output: {e}"))
}

fn run(args: Vec<OsString>, out: &mut impl Write) -> Result<u8, (u8, String)> {
    let Some(command) = args.first() else {
        return Err((2, HELP.into()));
    };
    if command == "--help" || command == "-h" || command == "--version" {
        if args.len() != 1 {
            return Err((2, "unexpected arguments".into()));
        }
        if command == "--version" {
            writeln!(out, "kush {}", env!("CARGO_PKG_VERSION")).map_err(output_error)?;
        } else {
            out.write_all(HELP.as_bytes()).map_err(output_error)?;
        }
        return Ok(0);
    }
    let name = command.to_string_lossy();
    let rest = &args[1..];
    match name.as_ref() {
        "new" => new_command(rest, out),
        "bindgen" => bindgen_command(rest, out),
        "fmt" => format_command(rest, out),
        "lint" => lint_command(rest, out),
        "test" => test_command(rest, out),
        "fuzz" => fuzz_command(rest, out),
        "core" | "kernel" => exchange_command(name.as_ref(), rest, out),
        "mir" => mir_command(rest, out),
        "build" if rest.len() >= 3 && rest[1] == "--lib" => library_command(rest, out),
        "check" | "build" | "run" if is_project_invocation(rest) => {
            project_command(name.as_ref(), rest, out)
        }
        _ => single_file_command(&args, out),
    }
}

/// `kush core <file.kush>` dumps a logical module in the kernel exchange
/// format; `kush kernel <file.kcore>` answers such a file with the Rust kernel.
fn exchange_command(
    command: &str,
    args: &[OsString],
    out: &mut impl Write,
) -> Result<u8, (u8, String)> {
    let [path] = args else {
        return Err((2, format!("usage: kush {command} <file>")));
    };
    let path = Path::new(path);
    let name = path.to_string_lossy();
    let source = fs::read_to_string(path).map_err(|e| (1, format!("cannot read {name}: {e}")))?;
    let text = if command == "core" {
        // Logic-only files use the logical checker; files that also contain
        // executable code export the logical half the executable checker admits.
        let checked = kush::check(&source)
            .or_else(|first| kush::executable::logical_module(&source).map_err(|_| first))
            .map_err(|e| (1, e.render(&name, &source)))?;
        kush::exchange::dump(&checked)
    } else {
        kush::exchange::answer(&source).map_err(|e| (1, format!("{name}: {e}")))?
    };
    out.write_all(text.as_bytes()).map_err(output_error)?;
    Ok(0)
}

/// `kush mir <file> [--stats] [codegen flags]` (FND-MIR): the CFG IR of
/// every function the builder covers, in its text form, or how many
/// functions it covers. With `kush build`'s codegen flags (`--release`,
/// `--backend llvm`, ...), the bodies are printed after the loop passes such
/// a build runs.
fn mir_command(args: &[OsString], out: &mut impl Write) -> Result<u8, (u8, String)> {
    const USAGE: &str = "usage: kush mir <file> [--stats] [--check] [--release] [--backend cranelift|llvm] [--target-cpu baseline|native] [--deferred-overflow|--no-deferred-overflow]";
    let Some(path) = args.first() else {
        return Err((2, USAGE.into()));
    };
    let mut stats = false;
    let mut check = false;
    let mut codegen = kush::native::CodegenOptions::default();
    let mut index = 1;
    while index < args.len() {
        if args[index] == "--stats" {
            stats = true;
        } else if args[index] == "--check" {
            check = true;
        } else if !codegen_argument(args, &mut index, &mut codegen, "mir")? {
            return Err((
                2,
                format!(
                    "unknown option '{}'\n{USAGE}",
                    args[index].to_string_lossy()
                ),
            ));
        }
        index += 1;
    }
    let path = Path::new(path);
    let name = path.to_string_lossy();
    let source = fs::read_to_string(path).map_err(|e| (1, format!("cannot read {name}: {e}")))?;
    let program = kush::program::load_path(path).map_err(|(sources, e)| {
        (
            1,
            sources.map_or_else(|| e.render(&name, &source), |s| s.render(&e)),
        )
    })?;
    // `--check`: the borrow checker's MIR, built before suspension lowering
    // (FND-BORROWCK-MIR).
    if check {
        let checked = kush::executable::check_program_unlowered(&program)
            .map_err(|e| (1, program.sources.render(&e)))?;
        let text = kush::mir::check_dump(&checked);
        out.write_all(text.as_bytes()).map_err(output_error)?;
        return Ok(0);
    }
    let checked =
        kush::executable::check_program(&program).map_err(|e| (1, program.sources.render(&e)))?;
    let text = if stats {
        let (built, total) = kush::mir::coverage(&checked);
        format!("MIR covers {built} of {total} functions.\n")
    } else {
        kush::mir::dump_with(&checked, codegen)
    };
    out.write_all(text.as_bytes()).map_err(output_error)?;
    Ok(0)
}

/// `kush build <file.kush> --lib lib<name>.a [codegen flags]` (KUSH-RUST-EXPORT).
fn library_command(args: &[OsString], out: &mut impl Write) -> Result<u8, (u8, String)> {
    let path = Path::new(&args[0]);
    let output = PathBuf::from(&args[2]);
    let mut codegen = kush::native::CodegenOptions::default();
    let mut index = 3;
    while index < args.len() {
        if !codegen_argument(args, &mut index, &mut codegen, "build")? {
            return Err(usage_error("build", &args[index].to_string_lossy()));
        }
        index += 1;
    }
    let name = path.to_string_lossy();
    let source = fs::read_to_string(path).map_err(|e| (1, format!("cannot read {name}: {e}")))?;
    let program = kush::program::load_path(path).map_err(|(sources, e)| {
        (
            1,
            sources.map_or_else(|| e.render(&name, &source), |s| s.render(&e)),
        )
    })?;
    let checked =
        kush::executable::check_program(&program).map_err(|e| (1, program.sources.render(&e)))?;
    let bindings = kush::native::build_library_and_bindings(&checked, &output, codegen)
        .map_err(|e| (1, e.render(&name, &source)))?;
    writeln!(
        out,
        "Built library {} and Rust bindings {}.",
        output.display(),
        bindings.display()
    )
    .map_err(output_error)?;
    Ok(0)
}

fn is_project_invocation(rest: &[OsString]) -> bool {
    rest.is_empty()
        || rest.first().is_some_and(|argument| {
            // A dash-prefixed argument that names a Kush source routes through
            // the single-file flow, so a missing file keeps its "cannot read"
            // error instead of usage help. Flags (`-o`, `--locked`,
            // `--manifest-path`) stay project arguments.
            argument.to_string_lossy().starts_with('-')
                && !argument.to_string_lossy().ends_with(".kush")
        })
}

fn project_command(
    command: &str,
    args: &[OsString],
    out: &mut impl Write,
) -> Result<u8, (u8, String)> {
    match command {
        "check" => {
            let mut manifest = None;
            let mut locked = false;
            let mut index = 0;
            while index < args.len() {
                match argument(args, index, command)? {
                    "--manifest-path" => {
                        manifest = Some(PathBuf::from(value(args, &mut index, command)?));
                    }
                    "--locked" => locked = true,
                    other => return Err(usage_error(command, other)),
                }
                index += 1;
            }
            let project = open_project(manifest)?;
            let summaries = project::check(&project, locked).map_err(project_error)?;
            for summary in summaries {
                writeln!(out, "{}", summary.render()).map_err(output_error)?;
            }
            Ok(0)
        }
        "build" => {
            let mut manifest = None;
            let mut output = None;
            let mut stats = false;
            let mut library = false;
            let mut codegen = kush::native::CodegenOptions::default();
            let mut locked = false;
            let mut index = 0;
            while index < args.len() {
                match argument(args, index, command)? {
                    "--manifest-path" => {
                        manifest = Some(PathBuf::from(value(args, &mut index, command)?));
                    }
                    "-o" => {
                        output = Some(PathBuf::from(value(args, &mut index, command)?));
                    }
                    "--stats" => stats = true,
                    "--locked" => locked = true,
                    "--lib" => library = true,
                    other => {
                        if !codegen_argument(args, &mut index, &mut codegen, command)? {
                            return Err(usage_error(command, other));
                        }
                    }
                }
                index += 1;
            }
            let project = open_project(manifest)?;
            let built = project::build(
                &project,
                &project::BuildOptions {
                    codegen,
                    output,
                    stats,
                    locked,
                    library,
                },
            )
            .map_err(project_error)?;
            if library {
                writeln!(
                    out,
                    "Built library {} and Rust bindings {}.",
                    built.output.display(),
                    built.output.with_extension("rs").display()
                )
                .map_err(output_error)?;
            } else {
                writeln!(
                    out,
                    "Built {} with {}.",
                    built.output.display(),
                    codegen.backend_name()
                )
                .map_err(output_error)?;
            }
            Ok(0)
        }
        "run" => {
            let mut manifest = None;
            let mut stats = false;
            let mut codegen = kush::native::CodegenOptions::default();
            let mut locked = false;
            let mut program_arguments = Vec::new();
            let mut index = 0;
            while index < args.len() {
                let text = argument(args, index, command)?;
                if text == "--" {
                    program_arguments.extend(args[index + 1..].iter().cloned());
                    break;
                }
                match text {
                    "--manifest-path" => {
                        manifest = Some(PathBuf::from(value(args, &mut index, command)?));
                    }
                    "--stats" => stats = true,
                    "--locked" => locked = true,
                    other => {
                        if !codegen_argument(args, &mut index, &mut codegen, command)? {
                            return Err(usage_error(command, other));
                        }
                    }
                }
                index += 1;
            }
            let project = open_project(manifest)?;
            out.flush().map_err(output_error)?;
            project::run(
                &project,
                &project::RunOptions {
                    codegen,
                    output: None,
                    stats,
                    locked,
                    arguments: program_arguments,
                },
            )
            .map_err(project_error)
        }
        _ => Err((2, format!("invalid command\n\n{HELP}"))),
    }
}

fn bindgen_command(args: &[OsString], out: &mut impl Write) -> Result<u8, (u8, String)> {
    let mut config = None;
    let mut check = false;
    let mut index = 0;
    while index < args.len() {
        match argument(args, index, "bindgen")? {
            "--check" => check = true,
            other if other.starts_with('-') => return Err(usage_error("bindgen", other)),
            other => {
                if config.is_some() {
                    return Err((2, "bindgen accepts exactly one Bridge.toml path".into()));
                }
                config = Some(PathBuf::from(other));
            }
        }
        index += 1;
    }
    let config = config.ok_or_else(|| (2, "bindgen requires a Bridge.toml path".into()))?;
    let report =
        kush::bindgen::run(&config, check).map_err(|error| (1, format!("bindgen: {error}")))?;
    out.write_all(report.render().as_bytes())
        .map_err(output_error)?;
    Ok(u8::from(check && report.changed()))
}

fn new_command(args: &[OsString], out: &mut impl Write) -> Result<u8, (u8, String)> {
    let mut directory = None;
    let mut name = None;
    let mut index = 0;
    while index < args.len() {
        match argument(args, index, "new")? {
            "--name" => {
                name = Some(
                    value(args, &mut index, "new")?
                        .to_string_lossy()
                        .into_owned(),
                );
            }
            other if other.starts_with('-') => return Err(usage_error("new", other)),
            other => {
                if directory.is_some() {
                    return Err((2, "new accepts exactly one directory path".into()));
                }
                directory = Some(PathBuf::from(other));
            }
        }
        index += 1;
    }
    let directory = directory.ok_or_else(|| (2, "new requires a directory path".into()))?;
    let created = project::new::create(&directory, name.as_deref()).map_err(project_error)?;
    writeln!(
        out,
        "Created {} (package {})",
        created.directory.display(),
        created.name
    )
    .map_err(output_error)?;
    Ok(0)
}

fn test_command(args: &[OsString], out: &mut impl Write) -> Result<u8, (u8, String)> {
    let mut manifest = None;
    let mut filter = None;
    let mut exact = false;
    let mut list = false;
    let mut nocapture = false;
    let mut locked = false;
    let mut index = 0;
    while index < args.len() {
        match argument(args, index, "test")? {
            "--manifest-path" => {
                manifest = Some(PathBuf::from(value(args, &mut index, "test")?));
            }
            "--exact" => exact = true,
            "--list" => list = true,
            "--nocapture" => nocapture = true,
            "--locked" => locked = true,
            other if other.starts_with('-') => return Err(usage_error("test", other)),
            other => {
                if filter.is_some() {
                    return Err((2, "test accepts at most one filter argument".into()));
                }
                filter = Some(other.to_owned());
            }
        }
        index += 1;
    }
    let project = open_project(manifest)?;
    let summary = project::test_project(
        &project,
        &project::TestOptions {
            filter,
            exact,
            list,
            nocapture,
            locked,
        },
        out,
    )
    .map_err(project_error)?;
    Ok(u8::from(summary.failed != 0))
}

/// `kush fuzz`: attack the run-time checks the prover could not discharge
/// (docs/proof-fuzz.md). Exits 1 when a counterexample was found.
fn fuzz_command(args: &[OsString], out: &mut impl Write) -> Result<u8, (u8, String)> {
    let mut manifest = None;
    let mut options = kush::fuzz::engine::Options::default();
    let mut list = false;
    let mut save = false;
    let mut report = false;
    let mut json = false;
    let mut locked = false;
    let mut index = 0;
    let number = |text: &OsString, what: &str| -> Result<u64, (u8, String)> {
        text.to_str()
            .and_then(|text| text.parse::<u64>().ok())
            .ok_or_else(|| (2, format!("fuzz: {what} must be a non-negative integer")))
    };
    while index < args.len() {
        match argument(args, index, "fuzz")? {
            "--manifest-path" => {
                manifest = Some(PathBuf::from(value(args, &mut index, "fuzz")?));
            }
            "--runs" => options.runs = number(value(args, &mut index, "fuzz")?, "--runs")? as usize,
            "--time" => {
                let seconds = number(value(args, &mut index, "fuzz")?, "--time")?;
                options.time = Some(std::time::Duration::from_secs(seconds));
            }
            "--seed" => options.seed = number(value(args, &mut index, "fuzz")?, "--seed")?,
            "--jobs" | "-j" => {
                options.jobs = number(value(args, &mut index, "fuzz")?, "--jobs")?.max(1) as usize;
            }
            "--list" => list = true,
            "--save" => save = true,
            "--report" => report = true,
            "--json" => json = true,
            "--locked" => locked = true,
            other if other.starts_with('-') => return Err(usage_error("fuzz", other)),
            other => {
                if options.filter.is_some() {
                    return Err((2, "fuzz accepts at most one filter argument".into()));
                }
                options.filter = Some(other.to_owned());
            }
        }
        index += 1;
    }
    let project = open_project(manifest)?;
    project::lock::verify_or_write(&project, locked).map_err(project_error)?;
    let found = kush::fuzz::fuzz_project(&project, &options, list, save, report, json, out)
        .map_err(project_error)?;
    Ok(u8::from(found != 0))
}

fn format_command(args: &[OsString], out: &mut impl Write) -> Result<u8, (u8, String)> {
    let mut check = false;
    let mut manifest = None;
    let mut files = Vec::new();
    let mut index = 0;
    while index < args.len() {
        match argument(args, index, "fmt")? {
            "--check" => check = true,
            "--manifest-path" => {
                manifest = Some(PathBuf::from(value(args, &mut index, "fmt")?));
            }
            other if other.starts_with('-') => return Err(usage_error("fmt", other)),
            other => files.push(PathBuf::from(other)),
        }
        index += 1;
    }
    if files.is_empty() {
        let project = open_project(manifest)?;
        let outcome = project::format::format_project(&project, check).map_err(project_error)?;
        for path in &outcome.changed {
            if check {
                writeln!(out, "{}: would be reformatted", path.display()).map_err(output_error)?;
            } else {
                writeln!(out, "Formatted {}", path.display()).map_err(output_error)?;
            }
        }
        if outcome.changed.is_empty() {
            writeln!(out, "{} files already formatted", outcome.unchanged).map_err(output_error)?;
        }
        return Ok(u8::from(check && !outcome.changed.is_empty()));
    }
    let mut changed = 0;
    for path in &files {
        let was_changed = project::format::format_file(path, check).map_err(project_error)?;
        if was_changed {
            changed += 1;
            if check {
                writeln!(out, "{}: would be reformatted", path.display()).map_err(output_error)?;
            } else {
                writeln!(out, "Formatted {}", path.display()).map_err(output_error)?;
            }
        }
    }
    if changed == 0 {
        writeln!(out, "{} files already formatted", files.len()).map_err(output_error)?;
    }
    Ok(u8::from(check && changed != 0))
}

/// `kush lint`: report (and with `--fix`, remove) explicit `drop(x)` calls
/// whose effect is already provided by automatic cleanup. See
/// `executable::redundant_drops` for the exact, conservative conditions.
fn lint_command(args: &[OsString], out: &mut impl Write) -> Result<u8, (u8, String)> {
    let mut fix = false;
    let mut manifest = None;
    let mut files = Vec::new();
    let mut index = 0;
    while index < args.len() {
        match argument(args, index, "lint")? {
            "--fix" => fix = true,
            "--manifest-path" => {
                manifest = Some(PathBuf::from(value(args, &mut index, "lint")?));
            }
            other if other.starts_with('-') => return Err(usage_error("lint", other)),
            other => files.push(PathBuf::from(other)),
        }
        index += 1;
    }
    let mut programs = Vec::new();
    if files.is_empty() {
        let project = open_project(manifest)?;
        let entry = project.package.entry_path();
        programs.push(project.load_program(&entry).map_err(project_error)?);
    } else {
        for path in &files {
            let name = path.to_string_lossy().into_owned();
            programs.push(kush::program::load_path(path).map_err(|(sources, error)| {
                (
                    1,
                    sources
                        .map_or_else(|| error.render(&name, ""), |sources| sources.render(&error)),
                )
            })?);
        }
    }
    // Collect findings per concrete file (the project program maps every
    // module into one span space).
    let mut per_file: std::collections::BTreeMap<PathBuf, Vec<Span>> =
        std::collections::BTreeMap::new();
    for program in &programs {
        let executable = kush::executable::check_program(program)
            .map_err(|error| (1, program.sources.render(&error)))?;
        for drop in executable.redundant_drops() {
            let Some(file) = program.sources.files.iter().find(|file| {
                drop.span.start >= file.base && drop.span.end <= file.base + file.text.len()
            }) else {
                continue;
            };
            if file.name.starts_with('<') {
                continue;
            }
            let local = Span::new(drop.span.start - file.base, drop.span.end - file.base);
            per_file
                .entry(PathBuf::from(&file.name))
                .or_default()
                .push(local);
        }
    }
    let mut remaining = 0usize;
    let mut fixed_total = 0usize;
    for (path, mut spans) in per_file {
        let name = path.display().to_string();
        let source =
            fs::read_to_string(&path).map_err(|e| (1, format!("cannot read {name}: {e}")))?;
        spans.sort_by_key(|span| span.start);
        let mut edits = Vec::new();
        for span in spans {
            let Some((start, end)) = drop_statement_range(&source, span) else {
                remaining += 1;
                let (line, column) = line_column(&source, span.start);
                writeln!(
                    out,
                    "{name}:{line}:{column}: redundant drop; automatic cleanup already releases this value (not removed: the statement is not alone on its line)"
                )
                .map_err(output_error)?;
                continue;
            };
            let (line, column) = line_column(&source, span.start);
            if !fix {
                remaining += 1;
                writeln!(
                    out,
                    "{name}:{line}:{column}: redundant drop; automatic cleanup releases this value"
                )
                .map_err(output_error)?;
            } else {
                edits.push((start, end));
            }
        }
        if fix && !edits.is_empty() {
            let mut edited = source.clone();
            for (start, end) in edits.iter().rev() {
                edited.replace_range(*start..*end, "");
            }
            if kush::parser::parse(&edited).is_err() {
                writeln!(
                    out,
                    "{name}: skipped {} fix(es): the edited source would not parse",
                    edits.len()
                )
                .map_err(output_error)?;
                remaining += edits.len();
                continue;
            }
            project::format::write_source_atomically(&path, &edited).map_err(project_error)?;
            fixed_total += edits.len();
            writeln!(out, "removed {} redundant drop(s) in {name}", edits.len())
                .map_err(output_error)?;
        }
    }
    if fixed_total == 0 && remaining == 0 {
        writeln!(out, "no redundant drops").map_err(output_error)?;
    }
    Ok(u8::from(remaining != 0))
}

/// The byte range to delete for one `drop(x);` statement. A statement alone on
/// its line removes the whole line; an inline statement (`{ drop(x); return .. }`)
/// removes just the statement and the space that joined it to its neighbour.
/// A trailing `//` comment keeps the statement in place, because deleting it
/// would comment out whatever follows.
fn drop_statement_range(source: &str, span: Span) -> Option<(usize, usize)> {
    let bytes = source.as_bytes();
    let mut end = span.end;
    while end < bytes.len() && matches!(bytes[end], b' ' | b'\t') {
        end += 1;
    }
    if bytes.get(end) != Some(&b';') {
        return None;
    }
    end += 1;
    let line_start = source[..span.start].rfind('\n').map_or(0, |at| at + 1);
    let line_end = source[end..]
        .find('\n')
        .map_or(source.len(), |at| end + at + 1);
    let suffix = source[end..line_end.min(source.len())].trim();
    if suffix.starts_with("//") || suffix.starts_with("/*") {
        return None;
    }
    if source[line_start..span.start].trim().is_empty() && suffix.is_empty() {
        return Some((line_start, line_end));
    }
    // Inline statement: drop the text and one adjoining space.
    let mut start = span.start;
    if start > 0
        && matches!(bytes[start - 1], b' ' | b'\t')
        && end < bytes.len()
        && matches!(bytes[end], b' ' | b'\t')
    {
        start -= 1;
    }
    Some((start, end))
}

/// 1-based line and column of a byte offset.
fn line_column(source: &str, offset: usize) -> (usize, usize) {
    let offset = offset.min(source.len());
    let line = source[..offset].matches('\n').count() + 1;
    let line_start = source[..offset].rfind('\n').map_or(0, |at| at + 1);
    (line, offset - line_start + 1)
}

fn open_project(manifest: Option<PathBuf>) -> Result<Project, (u8, String)> {
    let manifest = match manifest {
        Some(path) => {
            if path.is_dir() {
                // `--manifest-path <dir>` behaves like the default search.
                project::find_manifest(&path)
                    .ok_or_else(|| (2, format!("no Kush.toml found in {}", path.display())))?
            } else if !path.exists() {
                return Err((
                    2,
                    format!("project manifest {} does not exist", path.display()),
                ));
            } else {
                path
            }
        }
        None => {
            let current = env::current_dir()
                .map_err(|e| (1, format!("cannot determine current directory: {e}")))?;
            project::find_manifest(&current).ok_or_else(|| {
                (
                    2,
                    format!(
                        "no Kush.toml found in {} or any parent directory",
                        current.display()
                    ),
                )
            })?
        }
    };
    project::load(&manifest).map_err(project_error)
}

fn project_error(failure: project::Failure) -> (u8, String) {
    (1, failure.message().to_owned())
}

fn argument<'a>(
    args: &'a [OsString],
    index: usize,
    command: &str,
) -> Result<&'a str, (u8, String)> {
    args[index].to_str().ok_or_else(|| {
        (
            2,
            format!("{command}: arguments must be valid UTF-8 option names"),
        )
    })
}

fn value<'a>(
    args: &'a [OsString],
    index: &mut usize,
    command: &str,
) -> Result<&'a OsString, (u8, String)> {
    *index += 1;
    args.get(*index)
        .ok_or_else(|| (2, format!("{command}: option requires a value\n\n{HELP}")))
}

fn usage_error(command: &str, argument: &str) -> (u8, String) {
    (
        2,
        format!("{command}: unexpected argument '{argument}'\n\n{HELP}"),
    )
}

fn codegen_argument(
    args: &[OsString],
    index: &mut usize,
    options: &mut kush::native::CodegenOptions,
    command: &str,
) -> Result<bool, (u8, String)> {
    match args[*index].to_str() {
        Some("--release") => {
            // Keeps an earlier `--backend` choice.
            options.optimization = kush::native::Optimization::Speed;
            options.inline_scalar_callbacks = true;
        }
        Some("--backend") => match value(args, index, command)?.to_str() {
            Some("cranelift") => options.backend = kush::native::Backend::Cranelift,
            Some("llvm") => options.backend = kush::native::Backend::Llvm,
            _ => return Err((2, "--backend requires 'cranelift' or 'llvm'".into())),
        },
        Some("--deferred-overflow") => options.deferred_overflow = Some(true),
        Some("--no-deferred-overflow") => options.deferred_overflow = Some(false),
        Some("--target-cpu") => match value(args, index, command)?.to_str() {
            Some("native") => options.native_cpu = true,
            Some("baseline") => options.native_cpu = false,
            _ => return Err((2, "--target-cpu requires 'baseline' or 'native'".into())),
        },
        Some("--inline-scalars") => options.inline_scalar_callbacks = true,
        Some("--no-inline-scalars") => options.inline_scalar_callbacks = false,
        Some("--inline-calls") => options.inline_calls = true,
        Some("--no-inline-calls") => options.inline_calls = false,
        Some("--opt-level") => {
            options.optimization = match value(args, index, command)?.to_str() {
                Some("none") => kush::native::Optimization::None,
                Some("speed") => kush::native::Optimization::Speed,
                _ => return Err((2, "--opt-level requires 'none' or 'speed'".into())),
            };
        }
        _ => return Ok(false),
    }
    Ok(true)
}

fn single_file_command(args: &[OsString], out: &mut impl Write) -> Result<u8, (u8, String)> {
    let Some(command) = args.first() else {
        return Err((2, HELP.into()));
    };
    let run_like = command == "run" || command == "eval";
    let ast = command == "parse" && args.len() == 3 && args[2] == "--ast";
    let mut codegen = kush::native::CodegenOptions::default();
    let mut links = kush::native::LinkSpec::default();
    let mut build = false;
    let mut build_stats = false;
    if command == "build" && args.len() >= 4 && args[2] == "-o" {
        build = true;
        let mut index = 4;
        while index < args.len() {
            match args[index].to_str() {
                Some("--stats") => build_stats = true,
                Some("--link") | Some("--link-lib") => {
                    let flag = args[index].to_str().unwrap_or_default();
                    index += 1;
                    let Some(value) = args.get(index).and_then(|value| value.to_str()) else {
                        build = false;
                        break;
                    };
                    if flag == "--link" {
                        links.libraries.push(value.into());
                    } else {
                        links.system_libraries.push(value.to_owned());
                    }
                }
                _ => {
                    if !codegen_argument(args, &mut index, &mut codegen, "build")? {
                        build = false;
                        break;
                    }
                }
            }
            index += 1;
        }
    }
    let mut stats = (run_like && args.len() == 3 && args[2] == "--stats")
        || (command == "build" && build_stats);
    let mut program_arguments = Vec::new();
    let mut fuel = None;
    let mut run_file_valid = false;
    if run_like {
        let mut index = 2;
        run_file_valid = true;
        while index < args.len() {
            if args[index] == "--" {
                program_arguments.extend(args[index + 1..].iter().cloned());
                break;
            } else if args[index] == "--stats" {
                stats = true;
            } else if command == "eval" && args[index] == "--fuel" {
                let Some(steps) = args
                    .get(index + 1)
                    .and_then(|value| value.to_str())
                    .and_then(|value| value.parse::<usize>().ok())
                    .filter(|steps| *steps > 0)
                else {
                    return Err((2, "--fuel needs a positive step count".into()));
                };
                fuel = Some(steps);
                index += 1;
            } else if command != "run" || !codegen_argument(args, &mut index, &mut codegen, "run")?
            {
                run_file_valid = false;
                break;
            }
            index += 1;
        }
    }

    let valid = if command == "parse" {
        args.len() == 2 || ast
    } else if command == "build" {
        build
    } else if run_like {
        args.len() == 2 || run_file_valid
    } else {
        args.len() == 2
    };
    let known = ["parse", "lex", "resolve", "check", "build", "run", "eval"]
        .iter()
        .any(|name| command == name);
    if !known || !valid {
        return Err((2, format!("invalid arguments\n\n{HELP}")));
    }
    let path = Path::new(&args[1]);
    let name = path.to_string_lossy();
    let source = fs::read_to_string(path).map_err(|e| (1, format!("cannot read {name}: {e}")))?;
    let diagnostic = |e: Diagnostic| (1, e.render(&name, &source));
    // Commands that see a whole program load the root file plus its imports.
    let load = || -> Result<kush::program::Program, (u8, String)> {
        kush::program::load_path(path).map_err(|(sources, e)| {
            (
                1,
                sources.map_or_else(|| e.render(&name, &source), |s| s.render(&e)),
            )
        })
    };
    if command == "lex" {
        for token in kush::lexer::lex(&source).map_err(diagnostic)? {
            writeln!(
                out,
                "{}..{} {:?}",
                token.span.start, token.span.end, token.kind
            )
            .map_err(output_error)?;
        }
    } else if command == "resolve" {
        let program = load()?;
        let resolved = kush::resolve::resolve_program(&program)
            .map_err(|e| (1, program.sources.render(&e)))?;
        writeln!(
            out,
            "Resolved {name}: {} references across {} modules (names only).",
            resolved.references.len(),
            program.units.len()
        )
        .map_err(output_error)?;
    } else if command == "check" {
        let module = kush::parse(&source).map_err(diagnostic)?;
        if module.items.iter().any(|d| {
            matches!(
                &d.item.kind,
                ItemKind::Enum { total: false, .. }
                    | ItemKind::Struct { .. }
                    | ItemKind::Use(..)
                    | ItemKind::Trait { .. }
                    | ItemKind::Impl { .. }
            ) || matches!(&d.item.kind, ItemKind::Function(f) if !f.total)
        }) {
            let program = load()?;
            let checked = kush::executable::check_program(&program)
                .map_err(|e| (1, program.sources.render(&e)))?;
            writeln!(
                out,
                "Checked {name}: {} executable functions (value types, patterns, and declared effects).",
                checked.function_count()
            )
            .map_err(output_error)?;
        } else {
            let checked = kush::check(&source).map_err(diagnostic)?;
            writeln!(out, "Checked {name}: {} logical definitions (restricted kernel; ownership/effect/subtype checking is not implemented).", checked.definitions.len()).map_err(output_error)?;
        }
    } else if command == "build" || command == "run" || command == "eval" {
        let program = kush::timing::time("load and parse", load)?;
        let mut checked = kush::timing::time("check", || kush::executable::check_program(&program))
            .map_err(|e| (1, program.sources.render(&e)))?;
        if let Some(fuel) = fuel {
            checked.set_eval_fuel(fuel);
        }
        if command == "eval" {
            let argv = std::iter::once(&args[1])
                .chain(program_arguments.iter())
                .map(|value| value.as_encoded_bytes().to_vec())
                .collect();
            let host = kush::Host::process().with_args(argv);
            if stats {
                let (result, stats) = checked
                    .evaluate_with_host_and_stats(&mut io::stdin().lock(), out, &host)
                    .map_err(diagnostic)?;
                eprintln!("{}", stats.report());
                return Ok((result as u64 & 255) as u8);
            }
            let result = checked
                .evaluate_with_host(&mut io::stdin().lock(), out, &host)
                .map_err(diagnostic)?;
            return Ok((result as u64 & 255) as u8);
        }
        if command == "build" {
            let output = Path::new(&args[3]);
            if fs::canonicalize(path).ok() == fs::canonicalize(output).ok() {
                return Err(diagnostic(Diagnostic::new(
                    Span::default(),
                    "output must not overwrite the source file",
                )));
            }
            kush::native::build_with_codegen(&checked, output, stats, &links, codegen)
                .map_err(diagnostic)?;
            writeln!(
                out,
                "Built {} with {}.",
                output.display(),
                codegen.backend_name()
            )
            .map_err(output_error)?;
        } else {
            let scratch = kush::native::Scratch::new(&env::temp_dir()).map_err(diagnostic)?;
            let binary = scratch.path().join("program");
            kush::native::build_with_codegen(&checked, &binary, stats, &links, codegen)
                .map_err(diagnostic)?;
            return kush::project::runtime::run_artifact(&binary, &program_arguments)
                .map_err(project_error);
        }
    } else {
        let module = kush::parse(&source).map_err(diagnostic)?;
        if ast {
            writeln!(out, "{module:#?}").map_err(output_error)?;
        } else {
            writeln!(
                out,
                "Parsed {name}: {} declarations (syntax only).",
                module.items.len()
            )
            .map_err(output_error)?;
        }
    }
    Ok(0)
}

fn main() -> ExitCode {
    let args = env::args_os().skip(1).collect::<Vec<_>>();
    // The language server owns stdout as a framed JSON-RPC stream. Dispatch it
    // before locking stdout for the ordinary command printer.
    if args.first().is_some_and(|argument| argument == "lsp") {
        if let Err(message) = kush::language_server::parse_stdio_args(&args[1..]) {
            let _ = writeln!(io::stderr().lock(), "{message}");
            return ExitCode::from(2);
        }
        return match kush::language_server::run_stdio() {
            Ok(code) => ExitCode::from(code),
            Err(error) => {
                let _ = writeln!(io::stderr().lock(), "kush lsp: {error}");
                ExitCode::from(1)
            }
        };
    }
    let started = std::time::Instant::now();
    let outcome = run(args, &mut io::stdout().lock());
    kush::timing::add("total", started.elapsed());
    kush::timing::report();
    match outcome {
        Ok(code) => ExitCode::from(code),
        Err((code, message)) => {
            let _ = writeln!(io::stderr().lock(), "{message}");
            ExitCode::from(code)
        }
    }
}
