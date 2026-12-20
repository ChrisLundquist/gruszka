#!/bin/bash
# Shared with measure.sh. Only a lock directory means another batch
# could hold the lock. Other failures must not become an endless wait.
acquire_measure_lock() {
    local work=${GRUSZKA_WORK:-${TMPDIR:-/tmp}/gruszka-work}
    mkdir -p -- "$work" || return 1
    LOCK=$work/measure.lock
    until mkdir -- "$LOCK" 2>/dev/null; do
        # An owner may have released the lock since our mkdir failed.
        if [ ! -e "$LOCK" ] && mkdir -- "$LOCK" 2>/dev/null; then
            break
        fi
        if [ ! -d "$LOCK" ] || [ -L "$LOCK" ]; then
            echo "Cannot create measurement lock: $LOCK" >&2
            return 1
        fi
        sleep 5 || return 1
    done
    trap 'rmdir -- "$LOCK"' EXIT
}

if [ "${BASH_SOURCE[0]}" = "$0" ]; then
    acquire_measure_lock || exit 1
    "$@"
fi
