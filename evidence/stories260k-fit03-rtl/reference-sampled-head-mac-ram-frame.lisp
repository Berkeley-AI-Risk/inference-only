(in-package "ACL2")
(include-book "reference-sampled-head-ordered-work"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "../stage-02/rms-complete/rms-complete" :dir :fit14-source-library
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(defthmd s03-every-reference-final-normalization-lane-is-a-signed-sixteen-bit-activation
  (implies (unsigned-byte-p 6 lane)
    (signed-byte-p 16 (tp-read (list :n lane) (tp-run-plan (tp-rms :final :x 64 0 pos) ram rom tape) rom tape)))
  :hints (("Goal"
           :use ((:instance s14-real-rms-program-computes-64-a16-coordinates-with-positive-divisor
                            (q lane) (gain :final) (ell 0)))
           :in-theory (union-theories '(unsigned-byte-p integer-range-p natp (:e expt) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(local (defthmd s03-the-reference-tied-mac-uses-its-eighth-clock-to-retire
  (implies (s03-reference-logit-pin-state-p rom pos s)
    (equal (s03-reference-clock-retires-instruction-p rom s) (equal (tp-get :age s) 7)))
  :hints (("Goal"
           :use s03-the-reference-tied-logit-mac-decodes-exactly-the-dot-embedding-and-normalized-input-operands
           :in-theory (union-theories '(s03-reference-logit-pin-state-p s03-reference-clock-retires-instruction-p
                                        s03-sampled-latched-transaction-matches-p
                                        s03-sampled-decoded-transaction s03-sampled-decoded-instruction
                                        unsigned-byte-p integer-range-p nfix zp natp car-cons
                                        (:e tp-slot) (:e expt) (:e binary-+) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-a-reference-transaction-exposes-its-exact-decoded-destination
  (let ((decoded (s03-sampled-decoded-instruction s)))
    (equal (nth 2 (s03-sampled-decoded-transaction rom s)) (tp-address (cadar decoded) (cadr decoded))))
  :hints (("Goal"
           :in-theory (e/d (s03-sampled-decoded-transaction tp-transaction)
                           (tp-read tp-address tp-args tp-value s03-sampled-decoded-instruction))
           :do-not-induct t))))

(make-event
  (let* ((next '(mv-nth 0 (ts-cycle pins edge rom s)))
         (index '(tp-get :index s)) (row `(floor ,index 64)) (col `(mod ,index 64))
         (tape '(tp-get :tape s)) (ram '(tp-get :ram s))
         (dot `(tp-read (list :logit ,row) ,ram rom ,tape))
         (weight `(tp-read (list :rom :emb 0 ,row ,col) ,ram rom ,tape))
         (activation `(tp-read (list :n ,col) ,ram rom ,tape))
         (value `(+ ,dot (* ,weight ,activation))))
    `(defthmd s03-the-actual-released-reference-mac-clock-updates-only-its-selected-logit-at-retirement
       (implies (and (s03-reference-logit-pin-state-p rom pos s) (equal (car pins) 1)
                     (not (s03-sampled-reference-receives-clear-p s)))
         (and (equal (tp-read (list :n lane) (tp-get :ram ,next) rom ,tape)
                     (tp-read (list :n lane) ,ram rom ,tape))
              (equal (tp-read (list :logit probe) (tp-get :ram ,next) rom ,tape)
                     (if (and (equal (tp-get :age s) 7) (equal probe ,row)) (ifix ,value)
                       (tp-read (list :logit probe) ,ram rom ,tape)))))
       :hints (("Goal"
                :use (s03-the-reference-tied-mac-uses-its-eighth-clock-to-retire
                      s03-a-reference-transaction-exposes-its-exact-decoded-destination
                      s03-the-reference-tied-logit-mac-decodes-exactly-the-dot-embedding-and-normalized-input-operands
                      s03-an-uncancelled-service-clock-before-retirement-keeps-the-active-transaction
                      s03-a-released-reference-retirement-pin-writes-the-decoded-value-and-keeps-the-plan-schedule
                      (:instance s03-a-reference-logit-write-sets-only-its-addressed-logit
                                 (row ,row) (value ,value) (ram ,ram) (tape ,tape))
                      (:instance s14-projection-read-other-vector
                                 (src :n) (dst :logit) (j lane) (r ,row) (value ,value) (ram ,ram) (tape ,tape)))
                :in-theory (union-theories '(s03-reference-logit-pin-state-p nth car-cons cdr-cons
                                             (:e zp) (:e binary-+) (:e equal) (:e consp))
                                           (theory 'minimal-theory))
                :do-not '(preprocess)
                :do-not-induct t)))))
