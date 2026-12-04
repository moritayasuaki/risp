//! Narrow native bindings for the two deployed standard-library services.
//! Each request owns its curl handle or SQLite connection and all borrowed buffers.
#![deny(unsafe_op_in_unsafe_fn)]
#[allow(dead_code)]
#[path = "../../kernel/src/formats.rs"]
mod formats;
mod http;
mod sqlite;

pub use http::fetch;
pub use http::reply as http_reply;
pub use sqlite::execute;
