(in-package "SV")

(include-book "terminal-final-rms-lane" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "final-rms-normalizer-input-calendar" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "terminal-final-rms-reference-shape" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))
(local (include-book "std/lists/take" :dir :system))

(defun fq468-g50-final-rms-ordered-lane-clocks (ages lane prep image envs outs)
  (if (endp ages)
      t
    (and (fq468-g50-final-rms-modeled-lane-clocks prep (car ages) lane image envs outs)
         (fq468-g50-final-rms-ordered-lane-clocks (cdr ages) (+ 1 lane) prep image envs outs))))

(defun fq468-g50-final-rms-offer-calendar (ages prep)
  (if (endp ages)
      nil
    (cons (+ 66 (fq468-final-rms-lane-read-phase prep (car ages)))
          (fq468-g50-final-rms-offer-calendar (cdr ages) prep))))

(local
 (defthm fq468-final-rms-raw-offer-is-the-normalizer-capture-bus
   (and (equal (qfn-h-inraw-at k outs) (fq468-final-rms-raw-input-pin 'input-raw k outs))
        (equal (qfn-h-inexp-at k outs) (fq468-final-rms-raw-input-pin 'input-exponent k outs)))
   :hints (("Goal" :in-theory (enable qfn-h-inraw-at qfn$h-inraw qfn-h-inexp-at
                                      qfn$h-inexp fq468-final-rms-raw-input-pin)))
   :rule-classes nil))

(local
 (defthm fq468-final-rms-product-sublist-opens-at-the-indexed-lane
   (implies (and (natp lane) (posp n))
            (equal (take n (nthcdr lane values))
                   (cons (nth lane values) (take (1- n) (nthcdr (+ 1 lane) values)))))
   :hints (("Goal" :expand ((take n (nthcdr lane values)))
            :use ((:instance acl2::nthcdr-of-nthcdr (acl2::a 1) (acl2::b lane) (acl2::x values)))
            :in-theory (disable take nth acl2::nthcdr-of-nthcdr)
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq468-final-rms-offer-calendar-has-the-model-raw-words
   (let* ((outs (fq468-outputs envs initst))
          (calendar (fq468-g50-final-rms-offer-calendar ages prep))
          (raw (acl2::fq468-final-rms-raw-values frame image))
          (exponent (acl2::fq468-final-rms-source-exponent image)))
     (implies (and (natp lane)
                   (fq468-g50-final-rms-modeled-vector-and-root prep frame outs)
                   (fq468-g50-final-rms-ordered-lane-clocks ages lane prep image envs outs))
              (and (equal (fq468-final-rms-normalizer-input-words calendar outs)
                          (take (len ages) (nthcdr lane raw)))
                   (equal (fq468-final-rms-normalizer-input-exponents calendar outs)
                          (acl2::ssv-repeat (len ages) exponent)))))
   :hints (("Goal"
            :induct (fq468-g50-final-rms-ordered-lane-clocks
                     ages lane prep image envs (fq468-outputs envs initst))
            :in-theory (e/d (fq468-final-rms-normalizer-input-words fq468-final-rms-normalizer-input-exponents
                             acl2::ssv-repeat)
                            (fq468-outputs fsm-eval g50-candidate-board-fsm
                             fq468-g50-final-rms-modeled-vector-and-root fq468-g50-final-rms-modeled-lane-clocks
                             fq468-final-rms-lane-read-phase fq468-final-rms-raw-input-pin
                             qfn-h-inraw-at qfn-h-inexp-at acl2::fq468-final-rms-raw-values
                             acl2::fq468-final-rms-source-exponent logext take nthcdr nth))
            :do-not '(generalize eliminate-destructors))
           ("Subgoal *1/2"
            :use ((:instance fq468-g50-final-rms-model-lane-reaches-the-normalizer-ingress (age (car ages)))
                  (:instance fq468-final-rms-raw-offer-is-the-normalizer-capture-bus
                             (k (+ 66 (fq468-final-rms-lane-read-phase prep (car ages))))
                             (outs (fq468-outputs envs initst)))
                  (:instance fq468-final-rms-product-sublist-opens-at-the-indexed-lane
                             (n (len ages)) (values (acl2::fq468-final-rms-raw-values frame image))))
            :do-not-induct t))
   :rule-classes nil))

(defthm fq468-g50-final-rms-lane-offers-assemble-the-complete-model-raw-frame
  (let* ((outs (fq468-outputs envs initst))
         (raw (acl2::fq468-final-rms-raw-values frame image))
         (exponent (acl2::fq468-final-rms-source-exponent image))
         (history (fq468-final-rms-raw-frame clocks capture '(nil nil 0) outs)))
    (implies (and (fq468-g50-final-rms-modeled-vector-and-root prep frame outs)
                  (fq468-g50-final-rms-ordered-lane-clocks ages 0 prep image envs outs)
                  (equal (len ages) 256)
                  (fq468-final-rms-normalizer-capture-window clocks capture outs)
                  (equal (fq468-final-rms-normalizer-input-calendar clocks capture outs)
                         (fq468-g50-final-rms-offer-calendar ages prep)))
             (and (equal (first history) raw)
                  (equal (second history) (acl2::ssv-repeat 256 exponent))
                  (equal (third history) 0))))
  :hints (("Goal"
           :use ((:instance fq468-final-rms-normalizer-input-calendar-gives-the-complete-accepted-raw-frame
                            (k capture) (history '(nil nil 0)) (outs (fq468-outputs envs initst)))
                 (:instance fq468-final-rms-offer-calendar-has-the-model-raw-words (lane 0)))
           :in-theory (e/d (fq468-g50-final-rms-modeled-vector-and-root)
                           (fq468-outputs fsm-eval g50-candidate-board-fsm fqdf-p
                            fq468-final-rms-pack-vector-prefix acl2::ssv-isqrt acl2::ssv-rms-radicand
                            fq468-g50-final-rms-ordered-lane-clocks fq468-g50-final-rms-offer-calendar
                            fq468-final-rms-normalizer-capture-window fq468-final-rms-normalizer-input-calendar
                            fq468-final-rms-normalizer-input-words fq468-final-rms-normalizer-input-exponents
                            fq468-final-rms-raw-frame acl2::rp-capturable-mantissas
                            acl2::fq468-final-rms-raw-values acl2::fq468-final-rms-source-exponent acl2::ssv-repeat))
           :do-not-induct t))
  :rule-classes nil)
