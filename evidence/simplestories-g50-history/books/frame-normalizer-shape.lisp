; Fresh b12eadc binding adapted from the archived c070 pure-model refinement.
; Exact state and input interface from the pinned pure normalizer invariant.
(in-package "ACL2")
(include-book "nrm-model-shape" :uncertified-okp nil)
(set-ignore-ok t)
(defmacro nrm-with-regs (st body)
  `(b* (((list state fitlen fitsrc fitzero fitfirst layer job rows cap scan cand
               anynz allfit client cycles mem rd ridx rman rexp rlast fault
               sstate svalid sresult sfault ssource slow sshifted samount sleft
               sneg szero sbad)
         ,st))
     ,body))
(defmacro nrm-st ()
  '(list state fitlen fitsrc fitzero fitfirst layer job rows cap scan cand
         anynz allfit client cycles mem rd ridx rman rexp rlast fault
         sstate svalid sresult sfault ssource slow sshifted samount sleft
         sneg szero sbad))
(defmacro nrm-in ()
  '(list rst clear lock upfault startv flayer fjob inv inidx inraw inexp inlast
         resrdy donerdy))

(defund nrm-state-p (st)
  (nrm-with-regs st
    (and (true-listp st) (equal (len st) 34)
         (unsigned-byte-p 4 state) (unsigned-byte-p 6 fitlen) (signed-byte-p 8 fitsrc)
         (bitp fitzero) (signed-byte-p 8 fitfirst) (unsigned-byte-p 3 layer)
         (unsigned-byte-p 4 job) (unsigned-byte-p 10 rows) (unsigned-byte-p 10 cap)
         (unsigned-byte-p 10 scan) (signed-byte-p 8 cand) (bitp anynz) (bitp allfit)
         (bitp client) (unsigned-byte-p 32 cycles) (unsigned-byte-p 39556 mem)
         (unsigned-byte-p 58 rd) (unsigned-byte-p 10 ridx) (signed-byte-p 16 rman)
         (signed-byte-p 8 rexp) (bitp rlast) (bitp fault)
         (unsigned-byte-p 3 sstate) (bitp svalid) (signed-byte-p 64 sresult)
         (bitp sfault) (unsigned-byte-p 128 ssource) (unsigned-byte-p 128 slow)
         (unsigned-byte-p 128 sshifted) (unsigned-byte-p 6 samount) (bitp sleft)
         (bitp sneg) (bitp szero) (bitp sbad))))
(defund nrm-input-p (in)
  (b* (((list rst clear lock upfault startv flayer fjob inv inidx inraw inexp
              inlast resrdy donerdy)
        in))
    (and (true-listp in) (equal (len in) 14)
         (bitp rst) (bitp clear) (bitp lock) (bitp upfault) (bitp startv)
         (unsigned-byte-p 3 flayer) (unsigned-byte-p 4 fjob) (bitp inv)
         (unsigned-byte-p 10 inidx) (signed-byte-p 50 inraw) (signed-byte-p 8 inexp)
         (bitp inlast) (bitp resrdy) (bitp donerdy))))
