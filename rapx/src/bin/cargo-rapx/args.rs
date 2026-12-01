use clap::Parser;
use std::{
    env,
    path::{Path, PathBuf},
    sync::LazyLock,
};

use crate::CargoCli;

struct Arguments {
    /// a collection of `std::env::args()`
    args: Vec<String>,
    current_exe_path: PathBuf,
    rap_clean: bool,
}

impl Arguments {
    fn new() -> Self {
        fn rap_clean() -> bool {
            match env::var("RAPX_CLEAN")
                .ok()
                .map(|s| s.trim().to_ascii_lowercase())
                .as_deref()
            {
                Some("false") => false,
                _ => true, // clean is the preferred behavior
            }
        }

        let args: Vec<_> = env::args().collect();
        let path = env::current_exe().expect("Current executable path invalid.");
        rap_trace!("Current exe: {path:?}\tReceived args: {args:?}");

        Arguments {
            args,
            current_exe_path: path,
            rap_clean: rap_clean(),
        }
    }
}

pub fn rap_clean() -> bool {
    ARGS.rap_clean
}

static ARGS: LazyLock<Arguments> = LazyLock::new(Arguments::new);
static CLI: LazyLock<CargoCli> = LazyLock::new(|| {
    let cli = CargoCli::parse_from(env::args().take_while(|arg| *arg != "--"));
    cli
});

pub fn cargo_cli() -> &'static CargoCli {
    &CLI
}

/// `cargo rapx [rapx options] -- [cargo check options]`
///
/// Options before the first `--` are arguments forwarding to rapx.
/// Stuff all after the first `--` are arguments forwarding to cargo check.
pub fn rap_and_cargo_args() -> [&'static [String]; 2] {
    static GROUPS: LazyLock<[&'static [String]; 2]> = LazyLock::new(|| {
        let args = skip2();
        match args.iter().position(|arg| arg == "--") {
            Some(separator) => [&args[..separator], &args[separator + 1..]],
            None => [args, &[]],
        }
    });
    *GROUPS
}

pub fn get_arg(pos: usize) -> Option<&'static str> {
    ARGS.args.get(pos).map(|x| x.as_str())
}

pub fn skip2() -> &'static [String] {
    ARGS.args.get(2..).unwrap_or(&[])
}

pub fn current_exe_path() -> &'static Path {
    &ARGS.current_exe_path
}
