#!/usr/bin/env bash
# Report whether the private-origin publication threshold is met.
set -euo pipefail

readonly remote_name="origin"
readonly branch_name="main"
readonly threshold=20

if git rev-parse --verify --quiet "refs/remotes/${remote_name}/${branch_name}" >/dev/null; then
  local_count=$(git rev-list --count "${remote_name}/${branch_name}..HEAD")
else
  remote_head=$(git ls-remote --heads "${remote_name}" "${branch_name}")
  if [[ -n "${remote_head}" ]]; then
    remote_commit=${remote_head%%$'\t'*}
    local_count=$(git rev-list --count "${remote_commit}..HEAD")
  else
    local_count=$(git rev-list --count HEAD)
  fi
fi

printf 'Local commits awaiting publication: %s/%s\n' "${local_count}" "${threshold}"

if (( local_count < threshold )); then
  printf 'Push deferred: the 20-commit local milestone has not been reached.\n'
  exit 1
fi

printf 'Push gate satisfied; a push may now be performed.\n'
