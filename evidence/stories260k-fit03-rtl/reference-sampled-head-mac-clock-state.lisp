(in-package "ACL2")
(include-book "reference-sampled-head-ordered-work"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-sampled-full-head-live-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defthmd s03-the-tied-reference-transaction-retires-on-age-seven
  (implies (s03-reference-logit-pin-state-p rom pos s)
    (equal (s03-reference-clock-retires-instruction-p rom s) (equal (tp-get :age s) 7)))
  :hints (("Goal"
           :use s03-the-reference-tied-logit-mac-decodes-exactly-the-dot-embedding-and-normalized-input-operands
           :in-theory (union-theories '(s03-reference-logit-pin-state-p s03-reference-clock-retires-instruction-p
                                        s03-sampled-latched-transaction-matches-p
                                        s03-sampled-decoded-transaction s03-sampled-decoded-instruction
                                        unsigned-byte-p integer-range-p nfix natp car-cons
                                        (:e tp-slot) (:e expt) (:e binary-+) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-an-actual-released-reference-mac-clock-advances-the-exact-age-and-slot
  (let* ((next (mv-nth 0 (ts-cycle pins edge rom s)))
         (age (tp-get :age s)) (index (tp-get :index s))
         (retire (equal age 7)) (last (and retire (equal index 32767))))
    (implies (and (s03-reference-logit-pin-state-p rom pos s)
                  (equal (car pins) 1) (not (s03-sampled-reference-receives-clear-p s)))
      (and (equal (tp-get :age next) (if retire 0 (1+ age)))
           (equal (tp-get :index next) (if retire (if last 0 (1+ index)) index))
           (if last (not (tp-get :plan next)) (s03-reference-logit-pin-state-p rom pos next))
           (equal (tp-get :tape next) (tp-get :tape s))
           (implies (not retire) (equal (tp-get :ram next) (tp-get :ram s)))
           (equal (s03-reference-retiring-logit-p s)
                  (and retire (equal (mod index 64) 63))))))
  :hints (("Goal"
           :use (s03-the-tied-reference-transaction-retires-on-age-seven
                 s03-an-uncancelled-service-clock-before-retirement-keeps-the-active-transaction
                 s03-a-released-reference-retirement-pin-writes-the-decoded-value-and-keeps-the-plan-schedule
                 s03-a-released-reference-logit-pin-preserves-the-completed-arithmetic-before-retirement
                 s03-a-released-retiring-reference-logit-pin-preserves-the-completed-arithmetic-and-advances)
           :in-theory (union-theories '(s03-reference-logit-pin-state-p unsigned-byte-p integer-range-p
                                        nfix natp car-cons cdr-cons (:e consp) (:e expt) (:e binary-+) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(defthmd s03-the-trained-reference-mac-coefficient-does-not-depend-on-scratch-or-tape
  (equal (tp-read (list :rom :emb 0 row column) ram rom tape)
         (tp-read (list :rom :emb 0 row column) nil rom nil))
  :hints (("Goal"
           :in-theory (union-theories '(tp-read nth car-cons cdr-cons (:e zp) (:e binary-+) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t)))
