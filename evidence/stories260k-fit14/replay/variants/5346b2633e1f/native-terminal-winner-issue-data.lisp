; The final ISSUE data cut is shared by the service induction and intake proof.
(in-package "SV")

(include-book "native-terminal-window-history" :uncertified-okp nil
              :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s14-original-final-winner-issue-data-p (pins rom prior ref)
  (implies (and (equal (acl2::m5ds-phase pins ref) :run)
                (equal (s14-terminal-window-rank (m5d-vg-cursor-view prior)) 0))
    (s14-final-winner-issue-operands-match prior pins rom ref)))
