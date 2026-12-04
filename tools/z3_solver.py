"""Run SMT-LIB checks with either the Z3 executable or its shared library."""
import ctypes
from ctypes.util import find_library
import shutil
import subprocess


def solver():
    binary = shutil.which("z3")
    if binary:
        def solve_with_binary(source):
            result = subprocess.run([binary, "-smt2", "-in"], input=source, text=True,
                                    capture_output=True, timeout=60, check=True)
            return result.stdout.split()
        version = subprocess.check_output([binary, "--version"], text=True).strip()
        return version, solve_with_binary

    library = find_library("z3")
    if not library:
        raise RuntimeError("Install Z3 or its shared library to check these obligations.")
    lib = ctypes.CDLL(library)
    ptr = ctypes.c_void_p
    lib.Z3_mk_config.restype = ptr
    lib.Z3_mk_context.argtypes = [ptr]
    lib.Z3_mk_context.restype = ptr
    lib.Z3_del_config.argtypes = [ptr]
    lib.Z3_del_context.argtypes = [ptr]
    lib.Z3_eval_smtlib2_string.argtypes = [ptr, ctypes.c_char_p]
    lib.Z3_eval_smtlib2_string.restype = ctypes.c_char_p
    lib.Z3_get_full_version.restype = ctypes.c_char_p

    def solve_with_library(source):
        cfg = lib.Z3_mk_config()
        try:
            ctx = lib.Z3_mk_context(cfg)
        finally:
            lib.Z3_del_config(cfg)
        try:
            return lib.Z3_eval_smtlib2_string(ctx, source.encode("utf-8")).decode().split()
        finally:
            lib.Z3_del_context(ctx)

    return "Z3 " + lib.Z3_get_full_version().decode(), solve_with_library
