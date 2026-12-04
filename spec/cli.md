# Command-line options and recent-file backups

Build the backup example once and run it from the directory that contains your files. The following commands start in the Risp checkout.

```sh
work=$(mktemp -d)
target/debug/risp build examples/backup.risp -o "$work/backup"
mkdir "$work/incoming"
cd "$work/incoming"
printf 'first event\n' > today.log
"$work/backup" --since 24h --dry-run '*.log'
"$work/backup" --since 24h --output ../saved '*.log'
cat ../saved/today.log
```

Both backup commands print `today.log`. The first only previews the selection. The second creates `../saved/today.log` containing `first event` followed by a newline. Use `--help` for a summary of all options and defaults. You can also run the source with `risp /path/to/examples/backup.risp`. [Backup script](../examples/backup.risp)

## Define a command

`std/cli` is a pure Risp module. Declare each option or argument once and pass the same declarations to `cli-parse` and `cli-help`. Save this script as `repeat.risp`. Running `risp repeat.risp --count 3 hello` prints three lines of `hello`.

```lisp
(import "std/cli" cli-checked-option cli-argument cli-parse cli-help)

(def options () () (List (List String))
  (list (List String)
    (cli-checked-option "--count" "N" "1" "[0-9]+" "Number of repeats")
    (cli-argument "TEXT" "Line to repeat")))

(def repeat-lines () ((count I64) (line String)) Unit
  (if (i64-equal count +0) (unit)
    (begin (print (string-concat line ""))
           (repeat-lines (i64-sub count +1) line))))

(def main () ((argv (List String))) (Result Unit)
  (begin
    (let-ok parsed (cli-parse (options) argv))
    (let flags (field parsed 0))
    (if (map-has flags "--help")
      (ok (print (cli-help "repeat" "Repeat a line of text." (options))))
      (begin
        (let-ok count (from-checked (parse-u32 (map-get-or flags "--count" "")) "count exceeds U32"))
        (let line (list-get-or (field parsed 1) 0 ""))
        (ok (repeat-lines (u32-to-i64 count) line))))))
```

| Declaration | Input and parsed value |
|---|---|
| `(cli-flag "--quiet" "Suppress progress")` | Takes no value. Check its presence with `map-has`. A supplied flag has the value `"true"`. |
| `(cli-option "--output" "DIR" "backup" "Destination")` | Takes one string. The map contains the declared default when the option is omitted. |
| `(cli-checked-option "--count" "N" "1" "[0-9]+" "Repeats")` | Checks the entire value and default against a Risp regex. Convert the string with the desired numeric or domain parser to check its range. |
| `(cli-argument "FILE" "Input file")` | Requires one positional string. The positional list follows argument order. |
| `(cli-rest "EXTRA" "Additional files")` | Collects zero or more trailing positionals. Place it after all required positionals. |

`cli-parse` returns `(Result (Pair (Map String) (List String)))`. The parser accepts both `--name value` and `--name=value` and permits options before or after positionals. The last occurrence of a repeated option supplies its value. An empty string is a value. Numeric arguments such as `-2` may follow a value-taking option. Use `--name=--literal` for a value that resembles an option, and `--` to pass the remaining tokens as positionals. A single `-` is a positional. Unknown options, invalid values, missing arguments and extra positionals produce a diagnostic.

The parser reserves `-h` and `--help`. Encountering either while reading options selects help, skips the rest of the arguments and bypasses positional arity checks. `cli-help` generates usage, argument descriptions and defaults without writing to a stream. [Module](../stdlib/cli.risp) · [Interpreter and executable checks](../conformance/daily_cli.py)

## Backup behavior

- `--since` accepts an unsigned integer and one of `s`, `m`, `h` or `d`. The default is `24h`. A day is 86,400 seconds. The script samples the current Unix time once and selects regular files with modification times greater than or equal to the cutoff, including files dated in the future.
- Quote globs so the shell passes the complete pattern. `'*.log'` selects the current directory and `'**/*.log'` also descends into ordinary subdirectories. The selection preserves relative paths and sorted glob order. Directories and source symlinks are skipped.
- `--output` defaults to `backup`. It accepts relative or absolute directory paths. The script excludes an existing destination subtree, including on repeated runs. It rejects a destination equal to or above the working directory, a symlink as the destination root, and symlinks beneath it on selected output paths.
- The script validates the complete plan before copying. An empty plan and a dry run leave the destination untouched, including when it does not exist. Each completed copy prints one source path. A real copy replaces the destination entry atomically, so other hard links to the previous entry retain their contents. A later copy error leaves previously completed copies in place. The checks assume the source and destination trees remain stable during the run.
