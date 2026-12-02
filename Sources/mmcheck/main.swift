import Foundation
import MacroMicro

var options = RunOptions()
var out = "results/swift"
var arguments = CommandLine.arguments.dropFirst()
while let flag = arguments.popFirst() {
  let value = arguments.popFirst() ?? ""
  switch flag {
  case "--scopes": options.scopes = value.split(separator: ",").compactMap { Int($0) }
  case "--timeout": options.timeout = Double(value) ?? options.timeout
  case "--total": options.total = Double(value) ?? options.total
  case "--jobs": options.jobs = Int(value) ?? options.jobs
  case "--only": options.only = value
  case "--sections": options.sections = Set(value.split(separator: ",").map(String.init))
  case "--out": out = value
  default:
    FileHandle.standardError.write(Data("unknown option \(flag)\n".utf8))
    exit(2)
  }
}
let header =
  "mmcheck (Swift, CDCL SAT), scopes \(options.scopes), timeout \(Int(options.timeout))s per check, "
  + "\(Int(options.total))s for the run, \(options.jobs) jobs"
print(header)
let (results, lines) = await Runner.run(options) { print($0) }
try FileManager.default.createDirectory(atPath: out, withIntermediateDirectories: true)
let log = ([header] + lines + ["done"]).joined(separator: "\n") + "\n"
try log.write(toFile: out + "/run-log.txt", atomically: true, encoding: .utf8)
let encoder = JSONEncoder()
encoder.outputFormatting = [.prettyPrinted, .sortedKeys]
try encoder.encode(results).write(to: URL(fileURLWithPath: out + "/results.json"))
print("done")
