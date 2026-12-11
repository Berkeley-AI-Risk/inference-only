(in-package "ACL2")
(include-book "reference-sampled-active-dispatch"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/floor-mod" :dir :system))

(defund s03-reference-sampler-timing-ready-p (s)
  (and (member-eq (tp-get :phase s)
                  '(:read-score :gap :lookup :sum :draw-sum :draw-rot :multiply :read-mass :cross))
       (unsigned-byte-p 9 (tp-get :row s))
       (implies (eq (tp-get :phase s) :multiply)
         (unsigned-byte-p 6 (tp-get :bit-index s)))))

(defund s03-reference-sampler-clocks-left (s)
  (case (tp-get :phase s)
    (:read-score (+ 1090 (* 4 (- 512 (nfix (tp-get :row s))))))
    (:gap (+ 1089 (* 4 (- 512 (nfix (tp-get :row s))))))
    (:lookup (+ 1088 (* 4 (- 512 (nfix (tp-get :row s))))))
    (:sum (+ 1087 (* 4 (- 512 (nfix (tp-get :row s))))))
    (:draw-sum 1090)
    (:draw-rot 1089)
    (:multiply (+ 1024 (- 64 (nfix (tp-get :bit-index s)))))
    (:read-mass (* 2 (- 512 (nfix (tp-get :row s)))))
    (:cross (1- (* 2 (- 512 (nfix (tp-get :row s))))))
    (otherwise 0)))

(defthmd s03-the-reference-sampler-timing-budget-identifies-the-terminal-row
  (let ((left (s03-reference-sampler-clocks-left s)))
    (implies (s03-reference-sampler-timing-ready-p s)
      (and (posp left)
           (equal (equal left 1)
                  (and (eq (tp-get :phase s) :cross) (equal (tp-get :row s) 511)))
           (implies (eq (tp-get :phase s) :read-score)
             (equal (equal left 3138) (equal (tp-get :row s) 0))))))
  :hints (("Goal"
           :in-theory (enable s03-reference-sampler-timing-ready-p s03-reference-sampler-clocks-left
                              unsigned-byte-p integer-range-p)
           :do-not-induct t)))

(local (defthmd s03-incrementing-a-reference-sampler-row-wraps-at-511
  (implies (unsigned-byte-p 9 row)
    (equal (mod (1+ row) 512) (if (equal row 511) 0 (1+ row))))
  :hints (("Goal"
           :use ((:instance mod-of-nonneg-operands-base-case (x (1+ row)) (y 512)))
           :in-theory (e/d (unsigned-byte-p integer-range-p) (mod floor))
           :do-not-induct t))))

(local (defthmd s03-reference-sampler-timing-reads-only-the-fields-overwritten-by-a-step
  (equal (tp-get key (tp-set field value s))
         (if (equal key field) value (tp-get key s)))
  :hints (("Goal"
           :induct (put-assoc-equal field value s)
           :in-theory (enable tp-get tp-set put-assoc-equal)))))

(defthmd s03-a-reference-sampling-clock-before-completion-decrements-the-timing-budget
  (let* ((clock (ts-sample-clock rom s))
         (next (mv-nth 0 clock))
         (left (s03-reference-sampler-clocks-left s)))
    (implies (and (s03-reference-sampler-timing-ready-p s) (< 1 left))
      (and (s03-reference-sampler-timing-ready-p next)
           (equal (s03-reference-sampler-clocks-left next) (1- left))
           (not (mv-nth 2 clock)))))
  :hints (("Goal"
           :in-theory (e/d (s03-reference-sampler-timing-ready-p s03-reference-sampler-clocks-left
                            ts-sample-clock ts-update ts-write-row
                            s03-reference-sampler-timing-reads-only-the-fields-overwritten-by-a-step
                            s03-incrementing-a-reference-sampler-row-wraps-at-511
                            unsigned-byte-p integer-range-p)
                           (mod floor tp-get tp-set ts-row ts-u64 ts-rotl ts-product-step ts-cdf-cross-p
                            ts-advance tp-read tp-reply))
           :do-not-induct t)))

(local (defund s03-reference-timing-transport-successor (pins s)
  (mv-let (packet partial wait)
    (ts-parse (nth 6 (tp-get :rx s)) (tp-get :partial s) (tp-get :wait s))
    (declare (ignore packet))
    (ts-update (list :partial partial :wait wait)
               (tp-set :rx (tp-rx (cadr pins) (tp-get :rx s)) s)))))

(local (defthmd s03-the-reference-parser-and-receiver-do-not-change-the-sampler-timing
  (let ((transport (s03-reference-timing-transport-successor pins s)))
    (and (equal (s03-reference-sampler-timing-ready-p transport)
                (s03-reference-sampler-timing-ready-p s))
         (equal (s03-reference-sampler-clocks-left transport)
                (s03-reference-sampler-clocks-left s))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-reference-timing-transport-successor ts-update
                                        s03-reference-sampler-timing-reads-only-the-fields-overwritten-by-a-step
                                        s03-reference-sampler-timing-ready-p s03-reference-sampler-clocks-left
                                        car-cons cdr-cons (:e endp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-a-released-nonterminal-reference-pin-advances-the-sampler-timing-one-clock
  (let* ((clock (ts-cycle pins edge rom s))
         (next (mv-nth 0 clock))
         (left (s03-reference-sampler-clocks-left s)))
    (implies (and (equal (car pins) 1) (not (tp-get :tx s)) (not (tp-get :plan s))
                  (not (s03-sampled-reference-receives-clear-p s))
                  (s03-reference-sampler-timing-ready-p s) (< 1 left))
      (and (s03-reference-sampler-timing-ready-p next)
           (equal (s03-reference-sampler-clocks-left next) (1- left))
           (not (mv-nth 2 clock)))))
  :hints (("Goal"
           :use (s03-the-reference-parser-and-receiver-do-not-change-the-sampler-timing
                 (:instance s03-a-reference-sampling-clock-before-completion-decrements-the-timing-budget
                            (s (s03-reference-timing-transport-successor pins s))))
           :in-theory (union-theories '(ts-cycle ts-update s03-sampled-reference-receives-clear-p
                                        s03-reference-timing-transport-successor s03-reference-sampler-timing-ready-p
                                        s03-active-reference-dispatch-performs-the-sampler-clock-unless-clear-wins
                                        s03-reference-sampler-timing-reads-only-the-fields-overwritten-by-a-step
                                        member-equal car-cons cdr-cons (:e endp) (:e equal) (:e eql))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
