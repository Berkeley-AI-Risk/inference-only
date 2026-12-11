(in-package "ACL2")
(include-book "reference-sampled-head-mac-ram-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-sampled-head-clear-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "ihs/quotient-remainder-lemmas" :dir :system))

(local (defthmd s03-the-reference-clear-copy-uses-its-unmodified-integer-row
  (implies (natp index)
    (equal (tp-transaction (tp-decode (s03-reference-head-clear-block pos) index) ram rom tape)
           (list :copy '((:immediate 0)) (list :logit index) 0)))
  :hints (("Goal"
           :in-theory (e/d (s03-reference-head-clear-block tp-head tp-rms tp-block tp-decode tp-loop-env
                            tp-product tp-transaction tp-args tp-address tp-indices tp-index tp-value)
                           (tp-read floor mod))
           :do-not-induct t))))

(local (defthmd s03-the-clear-block-applies-one-ordered-zero-write-before-recursing
  (let* ((block (s03-reference-head-clear-block pos))
         (row (- 512 remaining)))
    (implies (and (posp remaining) (<= remaining 512))
      (equal (tp-run-block remaining block ram rom tape)
             (tp-run-block (1- remaining) block (tp-write (list :logit row) 0 ram) rom tape))))
  :hints (("Goal"
           :use ((:instance s03-the-reference-head-clear-and-logit-blocks-have-the-fixed-512-by-64-schedule
                            (index (- 512 remaining)))
                 (:instance s03-the-reference-clear-copy-uses-its-unmodified-integer-row
                            (index (- 512 remaining))))
           :expand ((tp-run-block remaining (s03-reference-head-clear-block pos) ram rom tape))
           :in-theory (union-theories '(posp natp zp nth car-cons cdr-cons
                                        (:e equal) (:e <) (:e binary-+) (:e unary--))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-a-zero-length-reference-clear-suffix-leaves-the-ram
  (equal (tp-run-block 0 block ram rom tape) ram)
  :hints (("Goal" :in-theory (union-theories '(tp-run-block (:e zp)) (theory 'minimal-theory))))))

(local (defun s03-clear-ram-frame-induction (remaining ram)
  (if (zp remaining) ram
    (s03-clear-ram-frame-induction (1- remaining)
      (tp-write (list :logit (- 512 remaining)) 0 ram)))))

(local (defthmd s03-a-reference-clear-suffix-zeroes-exactly-its-rows-and-frames-normalization
  (let ((after (tp-run-block remaining (s03-reference-head-clear-block pos) ram rom tape)))
    (implies (and (natp remaining) (<= remaining 512) (unsigned-byte-p 9 probe))
      (and (equal (tp-read (list :n lane) after rom tape) (tp-read (list :n lane) ram rom tape))
           (equal (tp-read (list :logit probe) after rom tape)
                  (if (<= (- 512 remaining) probe) 0
                    (tp-read (list :logit probe) ram rom tape))))))
  :hints (("Goal"
           :induct (s03-clear-ram-frame-induction remaining ram)
           :in-theory (union-theories '(s03-clear-ram-frame-induction (:induction s03-clear-ram-frame-induction)
                                        s03-a-zero-length-reference-clear-suffix-leaves-the-ram
                                        unsigned-byte-p integer-range-p zp natp posp (:e equal) (:e ifix)
                                        (:e expt) (:e <) (:e binary-+) (:e unary--) fold-consts-in-+)
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :use (s03-the-clear-block-applies-one-ordered-zero-write-before-recursing
                 (:instance s03-a-reference-logit-write-sets-only-its-addressed-logit
                            (row (- 512 remaining)) (value 0))
                 (:instance s14-projection-read-other-vector
                            (src :n) (dst :logit) (j lane) (r (- 512 remaining)) (value 0))))
          ("Subgoal *1/1"
           :expand ((tp-run-block remaining (s03-reference-head-clear-block pos) ram rom tape))))))

(defthmd s03-the-exact-released-reference-clear-phase-zeroes-every-logit-and-preserves-normalization
  (let* ((next (s03-sampled-reference-after-pins pins edge rom s))
         (tape (tp-get :tape s))
         (ram (tp-get :ram s))
         (cleared-ram (tp-get :ram next)))
    (implies (and (s03-reference-logit-clear-pin-state-p rom pos s)
                  (equal (tp-get :index s) 0) (equal (tp-get :age s) 0)
                  (equal (len pins) 4096) (unsigned-byte-p 9 probe)
                  (s03-reference-service-prefix-is-released-and-uncancelled-p pins edge rom s))
      (and (s03-reference-head-mac-entry-p rom pos next)
           (equal (tp-get :tape next) tape)
           (equal (tp-read (list :logit probe) cleared-ram rom tape) 0)
           (equal (tp-read (list :n lane) cleared-ram rom tape)
                  (tp-read (list :n lane) ram rom tape)))))
  :hints (("Goal"
           :use (s03-the-exact-4096-released-clear-pins-run-the-clear-block-before-the-reference-macs
                 (:instance s03-a-reference-clear-suffix-zeroes-exactly-its-rows-and-frames-normalization
                            (remaining 512) (ram (tp-get :ram s)) (tape (tp-get :tape s))))
           :in-theory (union-theories '(unsigned-byte-p integer-range-p (:e <) (:e equal) (:e natp) (:e expt) (:e binary-+) (:e unary--))
                                      (theory 'minimal-theory))
           :do-not-induct t)))
