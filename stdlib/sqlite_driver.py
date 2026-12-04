"""SQLite adapter invoked by std/sqlite with bound values. Each call owns one connection."""
import json
import math
import sqlite3
import sys


def bind(value):
    if isinstance(value, dict) and set(value) == {"$blob"} and isinstance(value["$blob"], str):
        return bytes.fromhex(value["$blob"])
    if isinstance(value, float) and not math.isfinite(value):
        raise ValueError("number exceeds finite SQLite REAL range")
    if value is None or isinstance(value, (str, int, float)):
        return value
    raise ValueError("expected a scalar SQLite parameter or a $blob hex object")


def portable(value):
    return {"$blob": value.hex()} if isinstance(value, bytes) else value


def execute(connection, statement, params, rows):
    if not isinstance(statement, str) or not isinstance(params, list):
        raise ValueError("expected a SQL statement and a parameter array")
    before = connection.total_changes
    cursor = connection.execute(statement, [bind(v) for v in params])
    if rows:
        if cursor.description is None:
            raise ValueError("query did not return columns")
        return {"columns": [col[0] for col in cursor.description],
                "rows": [[portable(v) for v in row] for row in cursor]}
    if cursor.description is not None:
        raise ValueError("use sqlite-query for statements returning rows")
    return {"changes": connection.total_changes - before, "lastrowid": cursor.lastrowid}


def main():
    path, mode, statement, payload = sys.argv[1:]
    if not path or mode not in ("query", "execute", "transaction"):
        raise ValueError("invalid SQLite request")
    values = json.loads(payload)
    connection = sqlite3.connect(path, timeout=5)
    try:
        # Explicit BEGIN covers DDL too. The caller cannot end or split this transaction.
        connection.execute("BEGIN")
        denied = {sqlite3.SQLITE_TRANSACTION, sqlite3.SQLITE_SAVEPOINT,
                  sqlite3.SQLITE_ATTACH, sqlite3.SQLITE_DETACH}
        finishing = False
        connection.set_authorizer(lambda action, *_: sqlite3.SQLITE_DENY if action in denied and not finishing
                                  else sqlite3.SQLITE_OK)
        if mode == "transaction":
            if not isinstance(values, list):
                raise ValueError("expected a list of transaction statements")
            result = []
            for item in values:
                if not isinstance(item, dict) or "sql" not in item:
                    raise ValueError("each transaction item needs a sql string and optional params array")
                result.append(execute(connection, item["sql"], item.get("params", []), False))
        else:
            result = execute(connection, statement, values, mode == "query")
        encoded = json.dumps(result, allow_nan=False, separators=(",", ":"))
        finishing = True
        connection.commit()
        print(encoded)
    finally:
        connection.close()


if __name__ == "__main__":
    try:
        main()
    except (KeyError, TypeError, ValueError, OverflowError, sqlite3.Error) as exc:
        print(str(exc), file=sys.stderr)
        sys.exit(1)
