//! Checked against the policy rendered by interpreter/lean/EditorBudget.lean.
pub const CPU_SECONDS: u64 = 5;
pub const LINUX_HARD_SECONDS: u64 = 6;
pub const MEMORY: usize = 268435456;
pub const SAMPLE_MS: u64 = 10;
pub const MEMORY_EXIT: i32 = 123;
pub const CPU_EXIT: i32 = 124;
pub const ISOLATION_EXIT: i32 = 125;
pub const MAC_PROFILE: &std::ffi::CStr = c"(version 1)(deny default (with no-log))";

pub fn cap(inherited: u64, requested: u64) -> u64 {
    inherited.min(requested)
}

pub fn admits(live: usize, growth: usize) -> bool {
    live <= MEMORY && growth <= MEMORY.saturating_sub(live)
}

pub fn sample_status(footprint: u64, cpu_ns: u64) -> i32 {
    if footprint == 0 {
        return ISOLATION_EXIT;
    }
    if footprint > MEMORY as u64 {
        return MEMORY_EXIT;
    }
    if cpu_ns >= CPU_SECONDS * 1_000_000_000 {
        return CPU_EXIT;
    }
    0
}
