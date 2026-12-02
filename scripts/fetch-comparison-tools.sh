#!/bin/sh
# Fetches the tools the Swift checker is compared against into .tools/, which git ignores.
# Each download is pinned by version and SHA-256 and is refused on a mismatch.
set -eu

root=$(cd "$(dirname "$0")/.." && pwd)
tools="$root/.tools"

fetch() {
  dir="$tools/$1" url=$2 sum=$3 file="$tools/$1/$(basename "$2")"
  mkdir -p "$dir"
  [ -f "$file" ] || curl -fL --proto '=https' --tlsv1.2 -o "$file" "$url"
  echo "$sum  $file" | shasum -a 256 -c - >/dev/null || { rm -f "$file"; echo "checksum mismatch: $file" >&2; exit 1; }
}

fetch alloy \
  https://github.com/AlloyTools/org.alloytools.alloy/releases/download/v6.2.0/org.alloytools.alloy.dist.jar \
  6b8c1cb5bc93bedfc7c61435c4e1ab6e688a242dc702a394628d9a9801edb78d
fetch java \
  https://github.com/adoptium/temurin21-binaries/releases/download/jdk-21.0.13.1%2B2/OpenJDK21U-jre_aarch64_mac_hotspot_21.0.13.1_2.tar.gz \
  848feb1906c7de79de4f8391636042193fbd46eff86e26299506c4656f62c260
fetch z3 \
  https://files.pythonhosted.org/packages/9f/08/914c3cc898098af6b2d4af02e6b332c71c495be21d0519f57d15b142ad01/z3_solver-5.4.1.0-py3-none-macosx_13_0_arm64.whl \
  9518a4cb03f49a38d4b1895b80910a12e0b0d144300472b95562426657396e01

[ -x "$tools/java/jre/Contents/Home/bin/java" ] || {
  mkdir -p "$tools/java/jre"
  tar -xzf "$tools/java/OpenJDK21U-jre_aarch64_mac_hotspot_21.0.13.1_2.tar.gz" -C "$tools/java/jre" --strip-components 1
}
[ -x "$tools/z3/venv/bin/python3" ] || {
  /usr/bin/python3 -m venv "$tools/z3/venv"
  "$tools/z3/venv/bin/python3" -I -m pip install --quiet --no-index --no-deps \
    "$tools/z3/z3_solver-5.4.1.0-py3-none-macosx_13_0_arm64.whl"
}

echo "java:  $tools/java/jre/Contents/Home/bin/java"
echo "alloy: $tools/alloy/org.alloytools.alloy.dist.jar"
echo "z3:    $tools/z3/venv/bin/python3"
