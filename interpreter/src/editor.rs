//! Host the editor written in Risp. The native view only renders widgets and
//! dialogs; the controller chooses which requests to make for each UI event.
#[cfg(risp_desktop)]
mod desktop;
#[cfg(risp_desktop)]
mod session;
#[cfg(risp_desktop)]
mod widgets;

pub(super) fn launch(file: Option<&str>) -> Result<u8, Box<dyn std::error::Error>> {
    #[cfg(risp_desktop)]
    {
        desktop::run(file)?;
        Ok(0)
    }
    #[cfg(not(risp_desktop))]
    {
        let _ = file;
        Err("This risp was built without desktop widgets. Install FLTK 1.4+ and a C++17 compiler, then run cargo install --locked --offline --path interpreter --features desktop-editor --force from the checkout.".into())
    }
}
