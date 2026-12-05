; Follow 128 fixed-divisor clocks and eight saturation clocks from each original projection cell.
(in-package "SV")
(include-book "fitted-trained-query-key-value-clear-and-saturation" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defconst *ts-qv-dividers* '(12 16 20))
(local (defthmd ts-qv-sites
 (implies (and (member-equal pc *ts-qv-dividers*) (member-equal bank *ts-qa-banks*))
   (and (unsigned-byte-p 8 pc) (not (member-equal pc (ts-qa-writers bank)))
        (member-equal pc '(12 16 20 55 69 73 86)) (ts-qs-sites-p (1+ pc)) (member-equal (1+ pc) *ts-qm-sites*)
        (ts-qs-clip-p (1+ pc)) (equal (ts-qm-bank (1+ pc)) (ts-matrix-div-bank pc))
        (equal (ts-fd-dest pc nil) (ts-norm-a "a_q" nil))))
 :hints (("Goal" :in-theory (enable ts-qa-writers ts-qs-sites-p ts-qs-clip-p ts-qm-bank ts-matrix-div-bank
    ts-fr-weight-bank ts-fd-dest member-equal)))))
(local (defthmd ts-qv-bounds
 (implies (and (member-equal pc *ts-qv-dividers*) (ts-fr-clock-p pc (ts-matrix-div-bank pc) age row env))
  (unsigned-byte-p 10 row))
 :hints (("Goal" :in-theory (enable ts-fr-clock-p ts-fr-width ts-matrix-div-bank ts-fr-weight-bank member-equal
  unsigned-byte-p integer-range-p)))))
(local (defthmd ts-qv-on-the-divider
 (let ((env (ts-qn-env p prior)))
 (implies (and (member-equal pc *ts-qv-dividers*) (member-equal bank *ts-qa-banks*) (ts-qn-bits-p p)
         (unsigned-byte-p 7 age) (unsigned-byte-p 9 probe) (ts-matrix-div-phase pc age row env))
    (equal (ts-fr-word bank probe (ts-row-state-after prior p)) (ts-fr-word bank probe prior))))
 :hints (("Goal" :use (ts-qv-sites (:instance ts-qv-bounds (env (ts-qn-env p prior)))
     ts-qa-on-any-live-clock-only-the-addressed-query-key-or-value-row-can-take-the-forty-bit-result)
    :in-theory (union-theories '(ts-qa-clock-p ts-qa-write-p ts-matrix-div-phase ts-matrix-div-clock ts-fr-clock-p ts-factor-clock-p (:e equal))
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-qv-age-bound
 (implies (and (natp age) (consp pins) (<= (+ age (len pins)) 128))
   (and (unsigned-byte-p 7 age) (natp (1+ age)) (<= (+ (1+ age) (len (cdr pins))) 128)))
 :hints (("Goal" :expand (len pins) :in-theory (enable unsigned-byte-p integer-range-p natp) :do-not-induct t))))
(defthmd ts-qv-the-three-scaling-divisions-preserve-all-three-projection-memories
 (implies (and (member-equal pc *ts-qv-dividers*) (member-equal bank *ts-qa-banks*) (unsigned-byte-p 9 probe)
      (natp age) (<= (+ age (len pins)) 128) (ts-matrix-div-pin-history-p pc age row pins prior))
    (equal (ts-fr-word bank probe (ts-row-replay pins prior)) (ts-fr-word bank probe prior)))
 :hints (("Goal" :induct (ts-qn-progress-induct age pins prior)
     :in-theory (union-theories '((:induction ts-qn-progress-induct)) (theory 'minimal-theory)))
   ("Subgoal *1/1" :expand ((ts-matrix-div-pin-history-p pc age row pins prior) (ts-row-replay pins prior))
    :in-theory (union-theories '(endp (:e equal)) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-qv-age-bound (:instance ts-qv-on-the-divider (p (car pins))))
    :expand ((ts-matrix-div-pin-history-p pc age row pins prior) (ts-row-replay pins prior))
    :in-theory (union-theories '(endp (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-qv-length
 (implies (and (equal (len digits) 63) (equal (len held) 60))
   (equal (len (ts-pr-division-pins read hold issue digits terminal held store)) 128))
 :hints (("Goal" :in-theory (union-theories '(ts-pr-division-pins ts-qn-window-pins len acl2::len-of-append
    (:e len) (:e binary-+) car-cons cdr-cons (:e consp) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-qv-first
 (equal (car (append (ts-pr-division-pins read hold issue digits terminal held store) future)) read)
 :hints (("Goal" :in-theory (union-theories '(ts-pr-division-pins binary-append endp car-cons cdr-cons (:e consp) (:e endp) (:e equal))
    (theory 'minimal-theory))))))
(local (defthmd ts-qv-contiguous
 (equal (ts-row-replay (ts-pr-division-pins read hold issue digits terminal held store) prior)
        (ts-row-replay (ts-qn-window-pins issue digits terminal held store) (ts-pr-fetch-state read hold prior)))
 :hints (("Goal" :expand ((:free (p ps st) (ts-row-replay (cons p ps) st)))
      :in-theory (union-theories '(ts-pr-division-pins ts-pr-fetch-state endp car-cons cdr-cons (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-qv-zero-env
 (equal (ts-mp-env-at 0 clips st) (ts-qn-env (car clips) st))
 :hints (("Goal" :in-theory (enable ts-mp-env-at ts-mp-state-at nth)))))
(defun ts-qv-divisor (pc) (if (member-equal pc '(12 16)) 256 512))
(defun ts-qv-rounded (pc raw) (acl2::s14-m1-op :div (logext 40 raw) (ts-qv-divisor pc) 0))
(defun ts-qv-row-entry-p (pc row ell pos limit read hold issue digits terminal held store clips prior)
 (let* ((division (ts-pr-division-pins read hold issue digits terminal held store)) (after (ts-row-replay division prior)))
  (and (member-equal pc *ts-qv-dividers*) (ts-matrix-div-domain pc row ell pos limit)
       (equal (len digits) 63) (equal (len held) 60) (equal (len clips) 8)
       (ts-ds-aligned-p pc 0 row ell pos limit (ts-qn-env read prior))
       (ts-clearing-clock-pins-p division prior) (ts-nc-live-window-p 8 clips after))))
(local (defthmd ts-qv-reached-clip
 (let* ((div (ts-pr-division-pins read hold issue digits terminal held store)) (after (ts-row-replay div prior))
        (raw (ts-fr-word (ts-matrix-div-bank pc) row prior)) (word (ts-qs-operand (1+ pc) clips after)))
 (implies (and (ts-qv-row-entry-p pc row ell pos limit read hold issue digits terminal held store clips prior)
        (member-equal bank *ts-qa-banks*) (unsigned-byte-p 40 raw))
   (and (ts-qm-entry-p (1+ pc) row 0 ell pos limit clips after) (ts-qs-sites-p (1+ pc))
        (unsigned-byte-p 64 word) (equal (logext 64 word) (ts-qv-rounded pc raw)))))
 :hints (("Goal" :use (ts-qv-sites (:instance ts-matrix-div-one-reached-division-supplies-the-entire-numerical-window-and-the-clipping-entry (next (car clips)))
      (:instance ts-fr-the-seven-projection-dividers-store-the-rounded-original-accumulator (next (car clips))))
    :in-theory (union-theories '(ts-qv-row-entry-p ts-qm-entry-p ts-matrix-div-bank ts-qv-zero-env ts-qv-contiguous ts-qv-rounded ts-qv-divisor ts-qs-operand (:e equal))
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (fgl::def-fgl-thm ts-qv-clip-in-sixteen-bits
 (equal (logext 16 (ts-norm-reference-word word)) (ts-pd-model-clip (logext 64 word))) :rule-classes nil))
(local (defthmd ts-qv-division-keeps-the-other-cells
 (let ((div (ts-pr-division-pins read hold issue digits terminal held store)))
 (implies (and (ts-qv-row-entry-p pc row ell pos limit read hold issue digits terminal held store clips prior)
      (member-equal bank *ts-qa-banks*) (unsigned-byte-p 9 probe))
    (equal (ts-fr-word bank probe (ts-row-replay div prior)) (ts-fr-word bank probe prior))))
 :hints (("Goal" :use (ts-qv-length (:instance ts-qv-first (future clips))
      (:instance ts-matrix-div-one-division-entry-determines-the-entire-clock-history (age 0) (stop 128)
          (pins (ts-pr-division-pins read hold issue digits terminal held store)) (future clips))
      (:instance ts-qv-the-three-scaling-divisions-preserve-all-three-projection-memories (age 0)
          (pins (ts-pr-division-pins read hold issue digits terminal held store))))
    :in-theory (union-theories '(ts-qv-row-entry-p (:e natp) (:e binary-+) (:e <) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-qv-all-three-attention-projections-store-the-rounded-saturated-original-row-after-136-clocks
 (let* ((bank-in (ts-matrix-div-bank pc)) (raw (ts-fr-word bank-in row prior))
        (after (ts-pr-finish-row read hold issue digits terminal held store clips prior)))
 (implies (and (ts-qv-row-entry-p pc row ell pos limit read hold issue digits terminal held store clips prior)
       (member-equal bank *ts-qa-banks*) (unsigned-byte-p 9 probe) (unsigned-byte-p 40 raw))
   (equal (ts-fr-word bank probe after)
     (if (and (equal bank bank-in) (equal row probe))
         (loghead 40 (ts-pd-model-clip (ts-qv-rounded pc raw))) (ts-fr-word bank probe prior)))))
 :hints (("Goal" :use (ts-qv-reached-clip ts-qv-sites ts-qv-division-keeps-the-other-cells
     (:instance ts-qs-query-key-and-value-initializers-and-clippers-store-the-program-result
       (pc (1+ pc)) (col 0) (pins clips) (prior (ts-row-replay (ts-pr-division-pins read hold issue digits terminal held store) prior)))
     (:instance ts-qv-clip-in-sixteen-bits
        (word (ts-qs-operand (1+ pc) clips (ts-row-replay (ts-pr-division-pins read hold issue digits terminal held store) prior)))))
   :in-theory (union-theories '(ts-qv-row-entry-p ts-pr-finish-row ts-qs-result (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
