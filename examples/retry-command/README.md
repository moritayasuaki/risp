# Retry a child command

From the Risp checkout, run the following commands. The command writes the literal text `hello $HOME` and a newline. Its project lock contains the installed retry package, so the example runs offline.

```sh
target/debug/risp examples/retry-command/main.risp --attempts 3 --delay-ms 250 --timeout-ms 1000 -- printf '%s\n' 'hello $HOME'
target/debug/risp build examples/retry-command/main.risp -o /tmp/retry-command
/tmp/retry-command --help
```

Put `--` before the executable to pass every following word literally, including a child option that starts with a dash. The child must be an executable found on PATH or selected by path. The retry script passes the executable and argument list directly to the OS.

Each attempt starts the child in the caller's working directory with the inherited environment. Its captured UTF-8 stdout and stderr are forwarded on their respective streams after it exits. A child status of zero ends the script successfully. A nonzero status, launch error or child deadline consumes one attempt. A final failure prints its diagnostic and exits with status 1. An attempt that times out has no captured output to forward. The deadline covers the direct child. Use `--timeout-ms 0` for an unlimited wait.

The default budget is three attempts with a 250 ms delay between failed attempts and a 30,000 ms timeout per child. Use `--attempts 1` for a single execution and `--delay-ms 0` for immediate retries. The first attempt starts without a delay. Children can modify files on each run, including before failing or timing out. [Retry package](../../registry/README.md) · [Command and effect checks](../../conformance/retry_command.py)
