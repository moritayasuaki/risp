pub(crate) fn emit(name: &str, args: &[String]) -> Option<String> {
    if matches!(name, "http-status" | "http-headers" | "http-body") {
        return super::pure_ops::emit(name, args, false);
    }
    let module = match risp_kernel::script_library(name) {
        Some(risp_kernel::ScriptLibrary::Binary) => "binary",
        Some(risp_kernel::ScriptLibrary::Regex) => "text_regex",
        Some(risp_kernel::ScriptLibrary::Services) => "service_codec",
        None if risp_kernel::is_format_op(name) => "formats",
        None => return None,
    };
    Some(format!(
        "{module}::{}({})",
        name.replace('-', "_"),
        args.join(", ")
    ))
}
