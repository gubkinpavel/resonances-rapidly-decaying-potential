#!/usr/bin/env bash
# Serialized `lake build`: the lock is shared with the neighbouring Lean projects.
set -uo pipefail
cd "$(dirname "$0")/.."
export PATH=/local/gubkin/.elan/bin:$PATH
exec flock /tmp/froese-lake.lock lake build "$@"
