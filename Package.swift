// swift-tools-version: 6.4
import PackageDescription

let native: [SwiftSetting] = [
  .swiftLanguageMode(.v6),
  .enableUpcomingFeature("ExistentialAny"),
  .enableUpcomingFeature("InternalImportsByDefault"),
  .enableUpcomingFeature("MemberImportVisibility"),
  .strictMemorySafety(),
  .treatAllWarnings(as: .error),
]

func library(_ name: String, needs dependencies: [Target.Dependency] = []) -> Target {
  .target(name: name, dependencies: dependencies, swiftSettings: native)
}

func tests(of name: String, data: Bool = false) -> Target {
  .testTarget(
    name: name + "Tests", dependencies: [.byName(name: name)], resources: data ? [.copy("testdata")] : [],
    swiftSettings: native)
}

let package = Package(
  name: "SwiftAlloy",
  platforms: [.macOS(.v27)],
  products: [
    .executable(name: "mmcheck", targets: ["mmcheck"])
  ],
  targets: [
    library("SATSolver"),
    library("Circuits", needs: ["SATSolver"]),
    library("MacroMicro", needs: ["Circuits"]),
    .executableTarget(name: "mmcheck", dependencies: ["MacroMicro"], swiftSettings: native),
    tests(of: "SATSolver"),
    tests(of: "Circuits"),
    tests(of: "MacroMicro", data: true),
  ]
)
