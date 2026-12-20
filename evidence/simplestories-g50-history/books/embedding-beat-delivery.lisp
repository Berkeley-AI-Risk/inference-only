(in-package "SV")

(include-book "embedding-width-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "embedding-weight-route" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/fgl/bitops" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/append" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (make-event
  '(def-svtv-generalized-thm fq468-embedding-beat-register-control-algebra
    :svtv fq468-embedding-beat-buffer :svtv-spec fq468-embedding-beat-buffer-spec
    :input-vars () :spec-override-vars () :override-vars (buffered push pop)
    :override-var-bindings ((reset 1) (rise-reset 1) (after-reset 1)
                            (rise-push push) (rise-pop pop))
    :unsigned-byte-hyps t :output-vars (input-ready output-valid next-valid)
    :concl (and (equal input-ready (if (equal buffered 0) 1 0))
                (equal output-valid buffered)
                (equal next-valid (cond ((equal push 1) 1)
                                        ((equal pop 1) 0)
                                        (t buffered))))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-beat-register-valid-tracks-its-push-and-pop
    :svtv-spec-thmname fq468-embedding-beat-register-control-algebra
    :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-embedding-beat-register-data-algebra
    :svtv fq468-embedding-beat-buffer :svtv-spec fq468-embedding-beat-buffer-spec
    :input-vars () :spec-override-vars () :override-vars (saved)
    :override-var-bindings ((reset 1) (rise-reset 1) (after-reset 1)
                            (push 0) (rise-push 0))
    :unsigned-byte-hyps t :output-vars (output-word next-word)
    :concl (and (equal output-word saved) (equal next-word saved))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-beat-register-retains-data-on-a-pop-or-idle-clock
    :svtv-spec-thmname fq468-embedding-beat-register-data-algebra
    :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-embedding-beat-register-sampled-algebra
    :svtv fq468-embedding-beat-buffer :svtv-spec fq468-embedding-beat-buffer-spec
    :input-vars () :spec-override-vars () :override-vars (buffered saved)
    :unsigned-byte-hyps t :output-vars (input-ready output-valid output-word)
    :concl (and (equal input-ready (if (equal buffered 0) 1 0))
                (equal output-valid buffered)
                (equal output-word saved))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-beat-register-exposes-its-sampled-word
    :svtv-spec-thmname fq468-embedding-beat-register-sampled-algebra
    :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-embedding-beat-route-control-algebra
    :svtv fq468-embedding-weight-route :svtv-spec fq468-embedding-weight-route-spec
    :input-vars () :spec-override-vars ()
    :override-vars (adapter-valid buffer-ready buffer-valid group-ready)
    :override-var-bindings ((phase 4) (fail 0) (meta-fail 0) (upstream 0) (clear 0))
    :unsigned-byte-hyps t :output-vars (adapter-beat-ready buffer-push buffer-pop group-take)
    :concl (let ((take (if (and (equal buffer-valid 1) (equal group-ready 1)) 1 0)))
             (and (equal adapter-beat-ready buffer-ready)
                  (equal buffer-push (if (and (equal adapter-valid 1) (equal buffer-ready 1)) 1 0))
                  (equal buffer-pop take) (equal group-take take)))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-beat-push-and-pop-do-not-require-defined-idle-data
    :svtv-spec-thmname fq468-embedding-beat-route-control-algebra
    :eliminate-override-vars :all :rule-classes nil)))

(defund fq468-beat-register-pin (name k outs)
  (lhs-eval-zx (cadr (hons-get name (fq468-embedding-beat-buffer-fsm-output-map))) (nth k outs)))

(defund fq468-beat-route-pin (name k outs)
  (lhs-eval-zx (cadr (hons-get name (fq468-embedding-weight-route-fsm-output-map))) (nth k outs)))

(defund fq468-beat-consumer-word (k outs)
  (lhs-eval-zx (cadr (hons-get 'beat-seen (fq468-embedding-raw-edge-fsm-output-map))) (nth k outs)))

(defund fq468-beat-pending (k outs)
  (if (equal (fq468-beat-register-pin 'buffered-seen k outs) 1)
      (list (fq468-beat-register-pin 'saved-seen k outs))
    nil))

(local (defthm fq468-beat-pending-is-a-true-list
  (true-listp (fq468-beat-pending k outs))
  :hints (("Goal" :in-theory (enable fq468-beat-pending)))
  :rule-classes :type-prescription))

(defund fq468-beat-delivery-clock (k envs outs)
  (let ((push (fq468-beat-register-pin 'push-seen k outs))
        (pop (fq468-beat-register-pin 'pop-seen k outs))
        (valid (fq468-beat-register-pin 'buffered-seen k outs))
        (word (fq468-beat-register-pin 'word-seen k outs)))
    (and (fq468-clock (fq468-embedding-beat-buffer-fsm-constraints) k envs outs)
         (fq468-clock (fq468-embedding-weight-route-fsm-constraints) k envs outs)
         (equal (fq468-beat-register-pin 'reset-seen k outs) 1)
         (equal (fq468-beat-register-pin 'rise-reset-seen (+ 1 k) outs) 1)
         (equal (fq468-beat-register-pin 'after-reset-seen (+ 2 k) outs) 1)
         (equal (fq468-beat-register-pin 'rise-push-seen (+ 1 k) outs) push)
         (equal (fq468-beat-register-pin 'rise-pop-seen (+ 1 k) outs) pop)
         (unsigned-byte-p 1 valid) (unsigned-byte-p 1 push) (unsigned-byte-p 1 pop)
         (implies (equal push 1)
                  (and (unsigned-byte-p 640 word)
                       (equal (fq468-beat-register-pin 'rise-word-seen (+ 1 k) outs) word)))
         (equal (fq468-beat-route-pin 'phase-seen k outs) 4)
         (equal (fq468-beat-route-pin 'owner-seen k outs) 2)
         (equal (fq468-beat-route-pin 'fail-seen k outs) 0)
         (equal (fq468-beat-route-pin 'meta-fail-seen k outs) 0)
         (equal (fq468-beat-route-pin 'upstream-seen k outs) 0)
         (equal (fq468-beat-route-pin 'clear-seen k outs) 0)
         (equal (fq468-beat-route-pin 'error-seen k outs) 0)
         (unsigned-byte-p 1 (fq468-beat-route-pin 'response-seen k outs))
         (unsigned-byte-p 1 (fq468-beat-route-pin 'adapter-ready-seen k outs))
         (unsigned-byte-p 1 (fq468-beat-route-pin 'adapter-valid-seen k outs))
         (unsigned-byte-p 1 (fq468-beat-route-pin 'group-ready-seen k outs))
         (implies (equal valid 1)
                  (unsigned-byte-p 640 (fq468-beat-register-pin 'saved-seen k outs))))))

(local (defthm fq468-beat-delivery-observers-are-the-same-physical-pins
  (let ((adapter (fq468-embedding-width-adapter-fsm-output-map))
        (buffer (fq468-embedding-beat-buffer-fsm-output-map))
        (route (fq468-embedding-weight-route-fsm-output-map)))
    (and (equal (cadr (hons-get 'ready-seen adapter)) (cadr (hons-get 'adapter-beat-ready route)))
         (equal (cadr (hons-get 'beat-valid adapter)) (cadr (hons-get 'adapter-valid-seen route)))
         (equal (cadr (hons-get 'input-ready buffer)) (cadr (hons-get 'buffer-ready-seen route)))
         (equal (cadr (hons-get 'output-valid buffer)) (cadr (hons-get 'buffer-valid-seen route)))
         (equal (cadr (hons-get 'push-seen buffer)) (cadr (hons-get 'buffer-push route)))
         (equal (cadr (hons-get 'pop-seen buffer)) (cadr (hons-get 'buffer-pop route)))
         (equal (cadr (hons-get 'next-valid buffer)) (cadr (hons-get 'buffered-seen buffer)))
         (equal (cadr (hons-get 'next-word buffer)) (cadr (hons-get 'saved-seen buffer)))))
  :hints (("Goal" :in-theory (enable fq468-embedding-width-adapter-fsm-output-map
                                    fq468-embedding-beat-buffer-fsm-output-map
                                    fq468-embedding-weight-route-fsm-output-map)))
  :rule-classes nil))

(local (defthm fq468-beat-delivery-clock-indices
  (implies (natp k)
           (and (integerp (+ 1 k)) (<= 1 (+ 1 k)) (equal (+ -1 (+ 1 k)) k)
                (integerp (+ 2 k)) (<= 2 (+ 2 k)) (equal (+ -2 (+ 2 k)) k)))
  :rule-classes nil))

(local (defthm fq468-beat-delivery-first-sample-has-no-overrides
  (implies (and (natp k) (svex-envlists-ovtestsimilar (take 3 (nthcdr k envs)) '(nil nil nil)))
           (and (svex-envlists-ovtestsimilar (take 1 (nthcdr k envs)) '(nil))
                (svex-envlists-ovtestsimilar (list (nth k envs)) '(nil))))
  :hints (("Goal" :in-theory (enable svex-envlists-ovtestsimilar take)))
  :rule-classes nil))

; The final pop changes the reader phase and asserts the local adapter and
; buffer reset. Use the low sample before the pop to identify the consumed word.
(defund fq468-beat-retirement-sample (k envs outs)
  (and (fq468-clock (fq468-embedding-beat-buffer-fsm-constraints) k envs outs)
       (fq468-clock (fq468-embedding-weight-route-fsm-constraints) k envs outs)
       (equal (fq468-beat-register-pin 'buffered-seen k outs) 1)
       (unsigned-byte-p 640 (fq468-beat-register-pin 'saved-seen k outs))
       (equal (fq468-beat-route-pin 'phase-seen k outs) 4)
       (equal (fq468-beat-route-pin 'owner-seen k outs) 2)
       (equal (fq468-beat-route-pin 'fail-seen k outs) 0)
       (equal (fq468-beat-route-pin 'meta-fail-seen k outs) 0)
       (equal (fq468-beat-route-pin 'upstream-seen k outs) 0)
       (equal (fq468-beat-route-pin 'clear-seen k outs) 0)
       (equal (fq468-beat-route-pin 'error-seen k outs) 0)
       (unsigned-byte-p 1 (fq468-beat-route-pin 'response-seen k outs))
       (unsigned-byte-p 1 (fq468-beat-route-pin 'adapter-ready-seen k outs))
       (unsigned-byte-p 1 (fq468-beat-route-pin 'adapter-valid-seen k outs))
       (equal (fq468-beat-route-pin 'group-ready-seen k outs) 1)))

(defthm fq468-g50-beat-retirement-sample-consumes-the-pending-word
  (let ((outs (fq468-outputs envs initst)))
    (implies (fq468-beat-retirement-sample k envs outs)
             (and (equal (fq468-beat-route-pin 'group-take k outs) 1)
                  (equal (fq468-beat-pending k outs)
                         (list (fq468-beat-consumer-word k outs))))))
  :hints (("Goal"
           :use (fq468-beat-delivery-clock-indices
                 fq468-beat-delivery-first-sample-has-no-overrides
                 fq468-beat-delivery-observers-are-the-same-physical-pins
                 fq468-g50-embedding-weight-payload-probes-share-the-physical-data-path
                 (:instance fq468-g50-beat-register-exposes-its-sampled-word (base-cycle k))
                 (:instance fq468-g50-embedding-weight-returns-enter-the-adapter-and-registered-beats-reach-the-reader
                   (base-cycle k)))
           :in-theory (e/d (fq468-beat-pending fq468-beat-retirement-sample
                            fq468-beat-register-pin fq468-beat-route-pin fq468-beat-consumer-word
                            fq468-clock fq468-outputs fq468-embedding-beat-buffer-fsm-output-map
                            fq468-embedding-weight-route-fsm-output-map fq468-embedding-raw-edge-fsm-output-map)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take
                            (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar))
           :do-not-induct t))
  :rule-classes nil)

(local (defthm fq468-g50-beat-delivery-clock-conserves-the-pending-word
  (let* ((outs (fq468-outputs envs initst))
         (take (equal (fq468-beat-route-pin 'group-take k outs) 1))
         (put (fq468-width-output-transfer-p k outs)))
    (implies (fq468-beat-delivery-clock k envs outs)
             (equal (append (if take (list (fq468-beat-consumer-word k outs)) nil)
                            (fq468-beat-pending (+ 2 k) outs))
                    (append (fq468-beat-pending k outs)
                            (if put (list (fq468-width-pin 'beat k outs)) nil)))))
  :hints (("Goal"
           :use (fq468-beat-delivery-clock-indices
                 fq468-beat-delivery-first-sample-has-no-overrides
                 fq468-beat-delivery-observers-are-the-same-physical-pins
                 fq468-g50-embedding-weight-payload-probes-share-the-physical-data-path
                 (:instance fq468-g50-beat-register-valid-tracks-its-push-and-pop
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k)))
                 (:instance fq468-g50-beat-register-retains-data-on-a-pop-or-idle-clock
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k)))
                 (:instance fq468-g50-registered-embedding-beat-captures-the-accepted-adapter-word
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k)))
                 (:instance fq468-g50-beat-push-and-pop-do-not-require-defined-idle-data
                   (base-cycle k))
                 (:instance fq468-g50-embedding-weight-returns-enter-the-adapter-and-registered-beats-reach-the-reader
                   (base-cycle k)))
           :in-theory (e/d (fq468-beat-pending fq468-beat-delivery-clock fq468-width-output-transfer-p
                            fq468-beat-register-pin fq468-beat-route-pin fq468-beat-consumer-word
                            fq468-width-pin fq468-clock fq468-outputs
                            fq468-embedding-width-adapter-fsm-output-map
                            fq468-embedding-beat-buffer-fsm-output-map
                            fq468-embedding-weight-route-fsm-output-map
                            fq468-embedding-raw-edge-fsm-output-map)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take
                            (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar))
           :do-not-induct t))
  :rule-classes nil))

(defun fq468-beat-delivery-window (n k envs outs)
  (if (zp n)
      t
    (and (fq468-beat-delivery-clock k envs outs)
         (fq468-beat-delivery-window (1- n) (+ 2 k) envs outs))))

(defun fq468-embedding-accepted-beats (n k outs)
  (if (zp n)
      nil
    (let ((rest (fq468-embedding-accepted-beats (1- n) (+ 2 k) outs)))
      (if (equal (fq468-beat-route-pin 'group-take k outs) 1)
          (cons (fq468-beat-consumer-word k outs) rest)
        rest))))

(local (defthm fq468-accepted-beats-extend-at-the-final-pop
  (implies (and (natp n)
                (equal (fq468-beat-route-pin 'group-take (fq468-after-clocks n k) outs) 1))
           (equal (fq468-embedding-accepted-beats (+ 1 n) k outs)
                  (append (fq468-embedding-accepted-beats n k outs)
                          (list (fq468-beat-consumer-word (fq468-after-clocks n k) outs)))))
  :hints (("Goal"
           :induct (fq468-embedding-accepted-beats n k outs)
           :expand ((fq468-embedding-accepted-beats (+ 1 n) k outs))
           :in-theory (e/d (fq468-after-clocks)
                           (fq468-beat-route-pin fq468-beat-consumer-word)))
          ("Subgoal *1/1"
           :expand ((fq468-embedding-accepted-beats 1 k outs)
                    (fq468-embedding-accepted-beats 0 (+ 2 k) outs))))
  :rule-classes nil))

(local (defthm fq468-beat-conservation-extends-through-incoming-suffix
  (implies (equal (append retired next) (append pending admitted))
           (equal (append retired (append next suffix))
                  (append pending (append admitted suffix))))
  :hints (("Goal"
           :use ((:instance acl2::associativity-of-append (a retired) (b next) (c suffix))
                 (:instance acl2::associativity-of-append (a pending) (b admitted) (c suffix)))
           :in-theory (disable acl2::associativity-of-append)))
  :rule-classes nil))

(defthm fq468-g50-beat-register-delivers-each-adapter-beat-in-order
  (let ((outs (fq468-outputs envs initst)))
    (implies (fq468-beat-delivery-window n k envs outs)
             (equal (append (fq468-embedding-accepted-beats n k outs)
                            (fq468-beat-pending (fq468-after-clocks n k) outs))
                    (append (fq468-beat-pending k outs)
                            (fq468-width-board-output-beats n k outs)))))
  :hints (("Goal"
           :induct (fq468-beat-delivery-window n k envs (fq468-outputs envs initst))
           :in-theory (e/d (fq468-beat-delivery-window fq468-embedding-accepted-beats
                            fq468-width-board-output-beats fq468-after-clocks
                            acl2::associativity-of-append)
                           (fq468-beat-delivery-clock fq468-beat-route-pin fq468-beat-consumer-word
                            fq468-width-output-transfer-p fq468-width-pin fq468-beat-pending))
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use (fq468-g50-beat-delivery-clock-conserves-the-pending-word
                 (:instance fq468-beat-conservation-extends-through-incoming-suffix
                   (retired (if (equal (fq468-beat-route-pin 'group-take k (fq468-outputs envs initst)) 1)
                                (list (fq468-beat-consumer-word k (fq468-outputs envs initst))) nil))
                   (admitted (if (fq468-width-output-transfer-p k (fq468-outputs envs initst))
                                 (list (fq468-width-pin 'beat k (fq468-outputs envs initst))) nil))
                   (pending (fq468-beat-pending k (fq468-outputs envs initst)))
                   (next (fq468-beat-pending (+ 2 k) (fq468-outputs envs initst)))
                   (suffix (fq468-width-board-output-beats (1- n) (+ 2 k) (fq468-outputs envs initst)))))
           :do-not-induct t))
  :rule-classes nil)

; The n live clocks end with the last beat still buffered. The next acceptance
; accounts for that beat even when it also ends the WEIGHT phase.
(defthm fq468-g50-embedding-consumes-the-reference-stripes-of-the-completed-group
  (let* ((outs (fq468-outputs envs initst))
         (words (fq468-width-board-input-words n k outs))
         (accepted (fq468-embedding-accepted-beats (+ 1 n) k outs))
         (end (fq468-after-clocks n k))
         (packed (acl2::ssv-pack-words words)))
    (implies (and (natp n)
                  (fq468-width-board-window n k envs outs)
                  (fq468-beat-delivery-window n k envs outs)
                  (equal (car (fq468-width-snapshot k outs)) 0)
                  (equal (fq468-beat-pending k outs) nil)
                  (fq468-beat-retirement-sample end envs outs)
                  (equal (len words) 640) (qpw-wordsp words)
                  (natp pair) (< pair 128))
             (and (equal (len accepted) 256)
                  (equal (nth (* 2 pair) accepted) (acl2::ssv-stripe packed (* 2 pair)))
                  (equal (nth (+ 1 (* 2 pair)) accepted) (acl2::ssv-stripe packed (+ 1 (* 2 pair)))))))
  :hints (("Goal"
           :use (fq468-g50-beat-register-delivers-each-adapter-beat-in-order
                 (:instance fq468-g50-beat-retirement-sample-consumes-the-pending-word
                   (k (fq468-after-clocks n k)))
                 (:instance fq468-accepted-beats-extend-at-the-final-pop (outs (fq468-outputs envs initst)))
                 fq468-g50-width-adapter-delivers-the-reference-stripes-of-the-completed-group)
           :in-theory (disable nth acl2::ssv-pack-words acl2::ssv-stripe
                               fq468-beat-delivery-window fq468-width-board-window
                               fq468-embedding-accepted-beats fq468-width-board-input-words
                               fq468-width-board-output-beats fq468-after-clocks)
           :do-not-induct t))
  :rule-classes nil)
