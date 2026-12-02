#!/bin/sh
# Runs every command of an Alloy model, one Analyzer process each, under a time limit per command and for the run.
# usage: scripts/run-alloy.sh <model.als> [scope] [seconds per command] [seconds for the run] [solver]
# Prints one tab-separated line per command: scope, index, kind, name, result, seconds. With ALLOY_OUT set, the
# Analyzer's output and the instances it found are kept in that folder.
set -eu

root=$(cd "$(dirname "$0")/.." && pwd)
java="$root/.tools/java/jre/Contents/Home/bin/java"
jar="$root/.tools/alloy/org.alloytools.alloy.dist.jar"
model=$1 scope=${2:-3} per=${3:-600} total=${4:-7200} solver=${5:-minisat}
[ -x "$java" ] && [ -f "$jar" ] || { echo "run scripts/fetch-comparison-tools.sh first" >&2; exit 1; }

work=$(mktemp -d)
keep=${ALLOY_OUT:-}
trap 'if [ -n "$keep" ]; then mkdir -p "$keep" && cp -R "$work"/. "$keep"/; fi; rm -rf "$work"' EXIT
name=$(basename "$model")
# The scope-3 clause names every kind; a larger scope raises each kind and leaves the exact scales alone.
sed -E "/^(check |\} for |run .* for )/ s/ 3 (Culture|Faction|Place|Character|Timeline|PlotEvent|Lexicon|Analytic|Claim|Candidate|MemberOf|Denies|ResidesIn|TakesPartIn|ParentOf|SplinterOf)(,|$)/ $scope \1\2/g; s/for 3 but 8 Int/for $scope but 8 Int/" \
  "$model" >"$work/$name"

count=$(cd "$work" && "$java" -jar "$jar" commands "$name" 2>/dev/null | grep -cE '^[0-9]+ *\. ')
began=$(date +%s)
i=0
while [ "$i" -lt "$count" ]; do
  now=$(date +%s)
  left=$((total - (now - began)))
  [ "$left" -gt 0 ] || { echo "run time limit of ${total}s reached" >&2; break; }
  limit=$((per < left ? per : left))
  t0=$(date +%s)
  set +e
  (cd "$work" && timeout "$limit" "$java" -Xss64m -Xmx16g -jar "$jar" exec -f -c "$i" -s "$solver" -t json \
    -o "solutions-$i" "$name" >"$work/out-$i.txt" 2>&1)
  code=$?
  set -e
  t1=$(date +%s)
  line=$(grep -E '^[0-9]+\. +(check|run) ' "$work/out-$i.txt" || true)
  if [ "$code" -eq 124 ]; then
    echo "$scope	$i	$(echo "$line" | awk '{print $2 "\t" $3}')	timeout	$((t1 - t0))"
  elif [ -n "$line" ]; then
    echo "$line" | awk -v s="$scope" -v i="$i" -v t="$((t1 - t0))" '{print s "\t" i "\t" $2 "\t" $3 "\t" $NF "\t" t}'
  else
    echo "$scope	$i	-	-	error	$((t1 - t0))"
  fi
  i=$((i + 1))
done
