(in-package "SV")

(include-book "projection-head-prefetch-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (fq468-prove-head-group-activation-clock
  fq468-g50-group-weight-transfer-prefetches-the-next-physical-column
  fq468-group-run-activation-algebra
  (take column group groups) ((phase 3) (columns 256))
  (write read read-address next-column)
  (let* ((admit (equal take 1))
         (last-column (equal column 255))
         (prefetch (and admit (or (not last-column) (< (+ 1 group) groups))))
         (next (if admit (if last-column 0 (+ 1 column)) column)))
    (and (equal write 0)
         (equal read (if prefetch 1 0))
         (implies prefetch (equal read-address next))
         (equal next-column next)))
  (and (< column 256) (< group groups))))
