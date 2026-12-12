import SwiftUI

// The window only presents the CLI's list, dry run and event stream.
// The compiled Risp runner owns the graph, all commands and failure handling.
@MainActor
final class Runner: ObservableObject {
    enum Project: String, CaseIterable {
        case workspace = "risp", demo = "wordcount"
        var initialTarget: String { self == .workspace ? "build" : "run" }
    }
    enum Phase: String { case ready = "Ready", running = "Running", passed = "Succeeded", failed = "Failed" }
    @Published private(set) var project = Project.workspace
    @Published var targets: [String] = []
    @Published var selected = Project.workspace.initialTarget
    @Published var input: URL?
    @Published var plan: [[String]] = []
    @Published var states: [String: Phase] = [:]
    @Published var phase = Phase.ready
    @Published var output = ""
    @Published var busy = false

    static func setting(_ name: String) -> String {
        guard let url = Bundle.main.url(forResource: name, withExtension: nil),
              let text = try? String(contentsOf: url, encoding: .utf8) else { return "" }
        return text.trimmingCharacters(in: .newlines)
    }

    let checkout = URL(fileURLWithPath: setting("checkout"), isDirectory: true)
    var demo: URL { checkout.appendingPathComponent("examples/task-runner/demo") }
    var binary: URL { checkout.appendingPathComponent("target/wordcount") }
    var inputArgs: [String] {
        guard project == .demo, let input else { return [] }
        return ["--input", input.path]
    }

    // Finder may not inherit the developer's shell PATH. Only use absolute
    // executable locations recorded by the local app build.
    static func environment() -> [String: String] {
        var env = ProcessInfo.processInfo.environment
        var paths: [String] = []
        for name in ["cargo", "rustc", "lake", "z3", "fltk-config"] {
            let path = setting(name)
            guard path.hasPrefix("/"), !path.contains(":"), FileManager.default.isExecutableFile(atPath: path)
            else { continue }
            let directory = URL(fileURLWithPath: path).deletingLastPathComponent().path
            if !paths.contains(directory) { paths.append(directory) }
            if name == "rustc" { env["RUSTC"] = path }
        }
        let inherited = env["PATH"] ?? "/usr/bin:/bin:/usr/sbin:/sbin"
        paths += inherited.split(separator: ":").filter { $0.hasPrefix("/") }.map(String.init)
        env["PATH"] = paths.joined(separator: ":")
        return env
    }

    // Only the bundled runner is started directly. A preview never runs the project.
    private func invoke(_ args: [String], receive: ([String]) -> Void) async -> Bool {
        let child = Process()
        guard let tool = Bundle.main.url(forAuxiliaryExecutable: "risp-tasks"),
              !Self.setting("checkout").isEmpty else {
            output = "Missing local runner or checkout path. Rebuild with risp tasks task-app."
            return false
        }
        child.executableURL = tool
        child.currentDirectoryURL = checkout
        child.arguments = project == .workspace ? ["--workspace"] + args : args
        child.environment = Self.environment()
        let pipe = Pipe()
        child.standardOutput = pipe
        child.standardError = pipe
        child.standardInput = FileHandle.nullDevice
        do {
            try child.run()
            for try await line in pipe.fileHandleForReading.bytes.lines {
                if let row = try? JSONDecoder().decode([String].self, from: Data(line.utf8)), !row.isEmpty {
                    receive(row)
                } else {
                    output += line + "\n"
                }
            }
            child.waitUntilExit()
            return child.terminationStatus == 0
        } catch {
            output += error.localizedDescription + "\nRebuild the app with risp tasks task-app.\n"
            return false
        }
    }

    func switchProject(_ next: Project) async {
        guard !busy, next != project else { return }
        project = next
        targets = []
        await preview(next.initialTarget)
    }

    func preview(_ target: String) async {
        guard !busy else { return }
        busy = true
        defer { busy = false }
        selected = target
        phase = .ready
        plan = []
        states = [:]
        output = ""
        if targets.isEmpty {
            guard await invoke(["--events", "list"], receive: { targets.append($0[0]) }) else {
                phase = .failed
                return
            }
        }
        if !(await invoke(["--dry-run", target] + inputArgs, receive: { plan.append($0) })) {
            plan = []
            phase = .failed
        }
    }

    func run() async {
        guard !busy, !plan.isEmpty else { return }
        busy = true
        states = [:]
        phase = .running
        output = ""
        let success = await invoke(["--events", selected] + inputArgs) { row in
            guard row.count >= 2 else { return }
            let step = row[1]
            if row[0] == "start" {
                states[step] = .running
                output += (output.isEmpty ? "" : "\n") + "› \(step)\n"
            } else if row.count == 4 {
                states[step] = row[0] == "done" ? .passed : .failed
                output += row[2] + row[3]
                if project == .demo && step == "build" && states[step] == .passed { output += "target/wordcount\n" }
            }
        }
        phase = success ? .passed : .failed
        busy = false
    }

    func chooseInput() {
        // A click can arrive while the app is in the background.
        guard let window = NSApp.mainWindow ?? NSApp.windows.first(where: { $0.canBecomeMain && $0.isVisible })
        else { return }
        let panel = NSOpenPanel()
        panel.directoryURL = demo
        panel.message = "Choose a UTF-8 text file for wordcount."
        panel.beginSheetModal(for: window) { response in
            guard response == .OK, let file = panel.url else { return }
            self.input = file
            Task { await self.preview(self.selected) }
        }
    }
}

private let accent = Color(red: 0.02, green: 0.49, blue: 0.43)
private let mint = Color(red: 0.44, green: 0.90, blue: 0.77)
private let ink = Color(red: 0.075, green: 0.115, blue: 0.145)

// Native scrolling keeps full test logs selectable and searchable with ⌘F.
private struct ConsoleText: NSViewRepresentable {
    let contents: String
    let followOutput: Bool

    func makeNSView(context: Context) -> NSScrollView {
        let scroll = NSTextView.scrollableTextView()
        scroll.drawsBackground = false
        if let view = scroll.documentView as? NSTextView {
            view.drawsBackground = false
            view.isEditable = false
            view.isRichText = false
            view.usesFindBar = true
            view.textContainerInset = NSSize(width: 13, height: 15)
            view.font = .monospacedSystemFont(ofSize: 13, weight: .regular)
            view.textColor = .white.withAlphaComponent(0.93)
        }
        return scroll
    }

    func updateNSView(_ scroll: NSScrollView, context: Context) {
        guard let view = scroll.documentView as? NSTextView, view.string != contents else { return }
        view.string = contents
        view.scrollRangeToVisible(NSRange(location: followOutput ? contents.utf16.count : 0, length: 0))
    }
}

struct Workspace: View {
    @StateObject private var runner = Runner()
    private let icons = ["check": "checkmark.shield", "effects": "waveform.path.ecg",
                         "test": "testtube.2", "build": "hammer", "run": "play",
                         "check-dev": "checkmark.seal", "test-rust": "testtube.2",
                         "test-risp": "testtube.2", "proofs": "function", "check-editor": "macwindow",
                         "check-editor-proofs": "function", "task-runner": "square.stack.3d.up"]
    private let titles = ["check": "Check source", "effects": "Inspect effects",
                          "test": "Run tests", "build": "Build workspace", "run": "Build & run",
                          "check-dev": "Development checks", "test-rust": "Rust tests",
                          "test-risp": "risp tests", "proofs": "Lean proofs", "check-editor": "Editor tests",
                          "check-editor-proofs": "Editor proofs", "task-runner": "Build task runner",
                          "build-rust": "Build Rust workspace", "bootstrap": "Bootstrap compiler",
                          "task-app": "Build tasks app", "editor-app": "Build editor app",
                          "check-task-runner": "Test task runner", "setup": "Release tooling",
                          "check-http": "Loopback tests"]

    private var title: String {
        if runner.project == .demo && runner.selected == "build" { return "Build executable" }
        if runner.project == .workspace && runner.selected == "check" { return "Release checks" }
        return titles[runner.selected] ?? runner.selected
    }

    var sidebar: some View {
        VStack(alignment: .leading, spacing: 6) {
            Label("risp tasks", systemImage: "square.stack.3d.up.fill")
                .font(.system(size: 21, weight: .bold, design: .rounded)).foregroundStyle(accent)
                .padding(.horizontal, 10).padding(.bottom, 10)
            Picker("Project", selection: Binding(get: { runner.project }, set: { project in
                Task { await runner.switchProject(project) }
            })) {
                ForEach(Runner.Project.allCases, id: \.self) { project in
                    Text(project.rawValue).tag(project)
                }
            }.pickerStyle(.segmented).labelsHidden().disabled(runner.busy).padding(.bottom, 14)
            Text("TARGETS").font(.caption.bold()).foregroundStyle(.secondary).padding(.leading, 10)
            ScrollView {
                VStack(spacing: 4) {
                    ForEach(runner.targets, id: \.self) { name in
                        let current = name == runner.selected
                        Button { Task { await runner.preview(name) } } label: {
                            HStack(spacing: 8) {
                                Image(systemName: icons[name] ?? "terminal").frame(width: 18)
                                Text(name).font(.system(.body, design: .monospaced, weight: .medium))
                                    .multilineTextAlignment(.leading)
                                Spacer(minLength: 0)
                                if current { Image(systemName: "chevron.right").font(.caption.bold()) }
                            }
                            .padding(9).contentShape(Rectangle())
                            .background(current ? accent : Color.clear, in: RoundedRectangle(cornerRadius: 8))
                            .foregroundStyle(current ? Color.white : .primary)
                        }.buttonStyle(.plain).disabled(runner.busy)
                    }
                }
            }.id(runner.project)
            Divider().padding(.vertical, 8)
            Button { NSWorkspace.shared.open(runner.project == .workspace ? runner.checkout : runner.demo) } label: {
                Label("Show project files", systemImage: "folder")
            }.buttonStyle(.plain).padding(8)
        }.padding(16).frame(width: 256)
    }

    var header: some View {
        HStack {
            VStack(alignment: .leading, spacing: 5) {
                Label(runner.project.rawValue, systemImage: "shippingbox").foregroundStyle(.secondary)
                Text(title).font(.system(size: 27, weight: .bold))
            }
            Spacer()
            Button { Task { await runner.run() } } label: {
                Label(runner.phase == .running ? "Running…" : "Run task", systemImage: "play.fill")
                    .fontWeight(.semibold).padding(.horizontal, 7)
            }.keyboardShortcut("r").buttonStyle(.borderedProminent).tint(accent).controlSize(.large)
                .disabled(runner.busy || runner.plan.isEmpty)
        }
    }

    private func step(_ name: String, number: Int) -> some View {
        let state = runner.states[name] ?? .ready
        return HStack(spacing: 5) {
            switch state {
            case .ready: Image(systemName: "\(number).circle").foregroundStyle(.secondary)
            case .running: ProgressView().controlSize(.small)
            case .passed: Image(systemName: "checkmark.circle.fill").foregroundStyle(accent)
            case .failed: Image(systemName: "xmark.circle.fill").foregroundStyle(.red)
            }
            Text(name).font(.system(.body, design: .monospaced))
        }.fixedSize().help(state.rawValue)
    }

    var steps: some View {
        let current = runner.plan.last { runner.states[$0[0]] != nil }?.first
        return ScrollViewReader { scroll in
            GeometryReader { bounds in
                ScrollView(.horizontal) {
                    HStack(spacing: 8) {
                        ForEach(runner.plan.indices, id: \.self) { index in
                            let name = runner.plan[index][0]
                            if index > 0 {
                                Rectangle().fill(.quaternary).frame(minWidth: 18).frame(height: 2)
                            }
                            step(name, number: index + 1).id(name)
                        }
                    }.frame(minWidth: bounds.size.width, alignment: .leading)
                }.onChange(of: current) { step in
                    if let step { scroll.scrollTo(step, anchor: .center) }
                    else if let first = runner.plan.first?.first { scroll.scrollTo(first, anchor: .leading) }
                }
            }
        }.frame(height: 28).id(runner.selected)
    }

    // Quote the human-readable preview only. Execution always uses an argv array.
    private func displayArgument(_ value: String) -> String {
        if !value.isEmpty && value.allSatisfy({ $0.isLetter || $0.isNumber || "/._-".contains($0) }) {
            return value
        }
        return "'" + value.replacingOccurrences(of: "'", with: "'\\''") + "'"
    }

    var console: some View {
        let preview = runner.phase == .ready
        let commands = runner.plan.map { row in
            row.dropFirst().map(displayArgument).joined(separator: " ")
        }.joined(separator: "\n\n")
        return VStack(spacing: 0) {
            HStack {
                Label(preview ? "Command preview" : "Output", systemImage: "terminal")
                Spacer()
                if !preview {
                    Button("Show plan") { Task { await runner.preview(runner.selected) } }
                        .buttonStyle(.plain).disabled(runner.busy)
                }
            }.font(.headline).padding(14).foregroundStyle(mint).background(.white.opacity(0.06))
            ConsoleText(contents: preview ? commands : runner.output, followOutput: !preview)
        }.background(ink, in: RoundedRectangle(cornerRadius: 12))
    }

    var body: some View {
        HStack(spacing: 0) {
            sidebar
            Divider()
            VStack(spacing: 22) {
                header
                steps
                if runner.project == .demo && runner.selected == "run" {
                    HStack {
                        Label("Input", systemImage: "doc.text").foregroundStyle(.secondary)
                        Text(runner.input?.lastPathComponent ?? "notes.txt").lineLimit(1)
                            .help(runner.input?.path ?? "demo/notes.txt")
                        Spacer()
                        if runner.input != nil {
                            Button("Reset") {
                                runner.input = nil
                                Task { await runner.preview(runner.selected) }
                            }
                        }
                        Button("Choose…") { runner.chooseInput() }
                    }.disabled(runner.busy)
                }
                console
                HStack {
                    Circle().fill(runner.phase == .failed ? Color.red : accent).frame(width: 8, height: 8)
                    Text(runner.phase.rawValue).fontWeight(.medium)
                    Spacer()
                    if runner.project == .demo && runner.states["build"] == .passed {
                        Button("Reveal executable") {
                            NSWorkspace.shared.activateFileViewerSelecting([runner.binary])
                        }
                    }
                    Label("Local · Full access", systemImage: "desktopcomputer").foregroundStyle(.secondary)
                }.frame(height: 24)
            }.padding(26).background(Color(nsColor: .textBackgroundColor))
        }.frame(minWidth: 835, minHeight: 515)
            .task { await runner.preview(runner.project.initialTarget) }
    }
}

@main
struct TasksApp: App {
    var body: some Scene {
        Window("risp tasks", id: "workspace") { Workspace() }
            .defaultSize(width: 1005, height: 640)
    }
}
