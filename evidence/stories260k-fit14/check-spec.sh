#!/bin/sh
set -eu

# Certify the reference program, contract and fitted startup logic.
source_dir=$(CDPATH='' cd -- "$(dirname -- "$0")/sources" && pwd)
acl2=$(command -v "${ACL2:-acl2}") || { echo 'Set ACL2 to the ACL2 executable.' >&2; exit 1; }
case "$acl2" in /*) ;; *) acl2="$PWD/$acl2" ;; esac
work=$(mktemp -d "${TMPDIR:-/tmp}/stories260k-spec.XXXXXXXX")
printf 'Specification certification and logs: %s\n' "$work"
cd "$work"
for book in program service service-v2 powerup-netlist powerup-boundary; do
    cp "$source_dir/$book.lisp" .
    "$acl2" > "$book.log" 2>&1 <<EOF
(certify-book "$book" 0 nil :ttags nil)
:q
EOF
    if ! test -s "$book.cert"; then
        tail -40 "$book.log" >&2
        exit 1
    fi
done
"$acl2" > readback.log 2>&1 <<'EOF'
(include-book "service-v2" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(assert-event (equal (cadr *tp-v2-top-event*) 'stories260k-inference-only))
(include-book "powerup-boundary" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(assert-event
 (and (getpropc 's14-pu-asynchronous-reset-holds-tx-idle-before-clocking 'theorem nil (w state))
      (getpropc 's14-pu-first-service-edge-has-reset 'theorem nil (w state))
      (getpropc 's14-pu-second-rise-also-samples-reset 'theorem nil (w state))))
(value-triple :stories260k-spec-readback-ok)
:q
EOF
if grep -Eiq 'ACL2 Error|\*\*\*\*\*\*\*\* FAILED|ABORTING' readback.log ||
   ! grep -Eq '^ACL2 !> :STORIES260K-SPEC-READBACK-OK$' readback.log; then
    tail -40 readback.log >&2
    exit 1
fi
echo 'Certified the reference program, protocol, V2 comparison rules and fitted startup logic.'
