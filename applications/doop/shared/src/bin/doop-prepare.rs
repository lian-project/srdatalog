use std::{env, path::Path, process::ExitCode};

const USAGE: &str = "Usage: doop-prepare [--full SCHEMA.json] SOURCE_DIR NEW_DEST_DIR
Without --full, prepare the micro DOOP relations (i32, strip trailing CR).
For full DOOP (i64, preserve CR), SCHEMA.json maps .facts filenames to arrays
of column types in program load order, e.g. {\"FormalParam.facts\":[\"i64\",\"string\",\"string\"]}.
Use the new directory as the facts input; it must not already exist.";

fn main() -> ExitCode {
    let args: Vec<_> = env::args_os().skip(1).collect();
    let (source, dest, schema) = match args.as_slice() {
        [flag] if flag == "--help" || flag == "-h" => {
            println!("{USAGE}");
            return ExitCode::SUCCESS;
        }
        [source, dest] if source != "--full" => (source, dest, None),
        [flag, schema, source, dest] if flag == "--full" => (source, dest, Some(Path::new(schema))),
        _ => {
            eprintln!("{USAGE}");
            return ExitCode::from(2);
        }
    };
    match doop_shared::prepared::prepare(Path::new(source), Path::new(dest), schema) {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("doop-prepare: {error}");
            ExitCode::FAILURE
        }
    }
}
