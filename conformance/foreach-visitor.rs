fn g2(x0: Vec<std::rc::Rc<dyn Fn(String, &mut dyn HostIo) -> std::io::Result<()>>>, host: &mut dyn HostIo) -> std::io::Result<()> {
    Ok(for x1 in x0 { (x1.clone())(String::from("\u{96ea}"), host)?; })
}
