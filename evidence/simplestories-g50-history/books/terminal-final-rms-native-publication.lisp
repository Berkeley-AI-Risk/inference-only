(in-package "SV")

(include-book "terminal-final-rms-model-selector-start" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "head-publication-native-projection" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local
 (defthm fq468-final-rms-model-exponent-is-in-the-publication-domain
   (let ((exponent (car (acl2::fq468-final-rms-reference frame image))))
     (and (signed-byte-p 8 exponent) (<= -101 exponent)))
   :hints (("Goal"
            :use ((:instance acl2::fq468-final-rms-model-exponent-fits-the-signed-head-input
                             (acl2::frame frame) (acl2::image image)))
            :in-theory (e/d (signed-byte-p integer-range-p)
                            (acl2::fq468-final-rms-reference
                             acl2::fq468-final-rms-model-exponent-fits-the-signed-head-input))))
   :rule-classes nil))

(defund fq468-g50-head-step-publication-window
    (cuts selector-start selector-clocks after reply-clocks slot xs input-exp image engine tiles envs outs)
  (let* ((argmax (fq468-g50-head-argmax-clock-view))
         (raw (fq468-head-shell-clock-fsm-output-map))
         (shell (fq468-g50-head-publication-view))
         (uart (fq468-g50-head-uart-result-view))
         (reply (fq468-g50-head-uart-reply-view))
         (ordinal (fq468-head-last-admission-ordinal selector-clocks selector-start argmax outs))
         (last (+ selector-start (* 2 (nfix ordinal))))
         (lead (+ 1 (nfix ordinal)))
         (publish (+ selector-start (* 2 lead)))
         (before (- selector-clocks lead))
         (offer (+ selector-start (* 2 selector-clocks)))
         (n (+ before 1 after))
         (end (+ publish (* 2 n)))
         (send (+ 2 end)))
    (and (natp selector-clocks) (natp after) (natp reply-clocks) (natp slot) (< slot 2049)
         (fq468-g50-head-selector-samples selector-clocks selector-start envs outs)
         (fq468-g50-head-result-cut-samples cuts 0 selector-start engine envs outs)
         (fq468-head-completed-group-cuts cuts 0 selector-start xs input-exp image
                                          engine tiles (fq468-g50-head-wrapper-view) outs)
         (fq468-head-transcript-spans-share-transfers selector-clocks (fq468-head-cut-clocks cuts)
                                                     selector-start argmax outs)
         (fq468-head-image-has-pinned-tied-regions image)
         (fq468-g50-head-shell-live-clock last envs outs)
         (equal (fq468-projection-tile-pin 'tape-count shell last outs) slot)
         (equal (fq468-projection-tile-pin 'winner-seen shell last outs) 0)
         (unsigned-byte-p 1 (fq468-projection-tile-pin 'ds-seen raw last outs))
         (unsigned-byte-p 1 (fq468-projection-tile-pin 'dv-seen raw last outs))
         (unsigned-byte-p 12 (fq468-projection-tile-pin 'held-seen raw last outs))
         (unsigned-byte-p 12 (fq468-projection-tile-pin 'gt-seen raw last outs))
         (not (equal (fq468-projection-tile-pin 'phase argmax offer outs) 4))
         (fq468-g50-head-selector-environment offer envs outs)
         (fq468-g50-head-selector-live-sample offer outs)
         (fq468-g50-head-winner-registers-known offer outs)
         (fq468-g50-head-publication-input-samples n publish envs outs)
         (fq468-g50-head-publication-input-sample end envs outs)
         (equal (fq468-projection-tile-pin 'phase shell end outs) 22)
         (fq468-g50-head-uart-route-sample end envs outs)
         (fq468-g50-head-uart-core-clock end envs outs)
         (equal (fq468-projection-tile-pin 'phase uart end outs) 2)
         (equal (fq468-projection-tile-pin 'clear-pending uart end outs) 0)
         (fq468-g50-head-uart-reply-samples reply-clocks send envs outs)
         (fq468-g50-head-uart-pad-launch-samples reply-clocks send envs outs)
         (equal (fq468-projection-tile-pin 'phase reply (+ send (* 2 reply-clocks)) outs) 4))))

(defund fq468-g50-head-step-publication-result
    (selector-start selector-clocks after reply-clocks slot xs input-exp image outs)
  (let* ((argmax (fq468-g50-head-argmax-clock-view))
         (shell (fq468-g50-head-publication-view))
         (reply (fq468-g50-head-uart-reply-view))
         (ordinal (fq468-head-last-admission-ordinal selector-clocks selector-start argmax outs))
         (lead (+ 1 (nfix ordinal)))
         (publish (+ selector-start (* 2 lead)))
         (before (- selector-clocks lead))
         (offer (+ selector-start (* 2 selector-clocks)))
         (n (+ before 1 after))
         (end (+ publish (* 2 n)))
         (send (+ 2 end))
         (winner (hc-tuple-id (fq468-head-model-winner xs input-exp image))))
    (and (equal (fq468-projection-tile-pin 'winner-transfer shell offer outs) 1)
         (equal (fq468-head-count-publication n publish 'generated-commit shell outs) 1)
         (equal (fq468-head-count-publication n publish 'token-transfer shell outs) 0)
         (equal (fq468-projection-tile-pin 'token-transfer shell end outs) 1)
         (equal (fq468-head-tape-word slot shell send outs) winner)
         (equal (fq468-uart-reply-pad-characters reply-clocks send reply
                                              (fq468-g50-head-uart-transmitter-view) outs)
                (fq468-uart-framed-reply (fq468-uart-step-frame winner))))))

(defthm fq468-g50-final-rms-and-completed-head-groups-publish-the-modeled-step
  (let* ((outs (fq468-outputs envs initst))
         (normalized (acl2::fq468-final-rms-reference frame image))
         (values (cdr normalized))
         (exponent (car normalized))
         (exp-byte (loghead 8 exponent))
         (output (+ 2 start (* 2 input-clocks)))
         (captured (+ output (* 2 output-clocks)))
         (done (+ captured (* 2 wait)))
         (head (+ 2 done))
         (selector-start (+ 4 head))
         (consumer (fq468-g50-terminal-head-consumer-view))
         (records (fq468-post-frame-input-records 512 selector-start consumer outs)))
    (implies (and (fq468-g50-final-rms-complete-normalizer-window
                   prep frame image ages start input-clocks output-clocks envs outs)
                  (natp wait)
                  (fq468-g50-final-rms-capture-position 0 exp-byte output outs)
                  (fq468-g50-final-rms-done-wait wait captured envs outs)
                  (fq468-g50-final-rms-done-clock t done envs outs)
                  (fq468-g50-head-start-clock-pair head envs outs)
                  (fq468-g50-head-load-clock-window 256 selector-start envs outs)
                  (fq468-g50-head-step-publication-window
                   cuts selector-start selector-clocks after reply-clocks slot values exponent image
                   engine tiles envs outs))
             (and (equal records (fq468-post-frame-reference-records 256 0 values exp-byte))
                  (fq468-g50-head-step-publication-result
                   selector-start selector-clocks after reply-clocks slot values exponent image outs))))
  :hints (("Goal"
           :use (fq468-g50-final-rms-modeled-frame-opens-an-empty-vocabulary-selector
                 fq468-g50-final-rms-modeled-frame-supplies-all-physical-head-activations
                 fq468-final-rms-model-exponent-is-in-the-publication-domain
                 (:instance fq468-g50-head-publishes-the-winner-of-the-completed-physical-projection
                            (selector-start (+ 8 start (* 2 input-clocks) (* 2 output-clocks) (* 2 wait)))
                            (xs (cdr (acl2::fq468-final-rms-reference frame image)))
                            (input-exp (car (acl2::fq468-final-rms-reference frame image)))))
           :in-theory (e/d (fq468-outputs fq468-g50-head-selector-starts-at-row-zero
                            fq468-g50-final-rms-complete-normalizer-window fq468-g50-final-rms-normalizer-windows
                            fq468-g50-head-step-publication-window fq468-g50-head-step-publication-result)
                           (fsm-eval g50-candidate-board-fsm acl2::fq468-final-rms-reference
                            fq468-g50-final-rms-modeled-vector-and-root fq468-g50-final-rms-ordered-lane-clocks
                            fq468-g50-final-rms-offer-calendar qfh-accepted-start qfh-physical-window qfn-state-at
                            fq468-final-rms-normalizer-capture-window fq468-final-rms-normalizer-input-calendar
                            fq468-final-rms-normalizer-drain-window fq468-final-rms-output-window
                            fq468-g50-final-rms-capture-position fq468-g50-final-rms-done-wait
                            fq468-g50-final-rms-done-clock fq468-g50-head-start-clock-pair fq468-g50-head-load-clock-window
                            fq468-head-cut-clocks fq468-head-last-admission-ordinal fq468-head-best-row
                            fq468-g50-head-selector-samples fq468-g50-head-result-cut-samples
                            fq468-head-completed-group-cuts fq468-head-transcript-spans-share-transfers
                            fq468-head-image-has-pinned-tied-regions fq468-head-model-winner
                            fq468-g50-head-shell-live-clock fq468-g50-head-selector-environment
                            fq468-g50-head-selector-live-sample fq468-g50-head-winner-registers-known
                            fq468-g50-head-publication-input-samples fq468-g50-head-publication-input-sample
                            fq468-g50-head-uart-route-sample fq468-g50-head-uart-core-clock
                            fq468-g50-head-uart-reply-samples fq468-g50-head-uart-pad-launch-samples
                            fq468-projection-tile-pin fq468-head-count-publication fq468-head-tape-word
                            fq468-post-frame-input-records fq468-post-frame-reference-records
                            fq468-uart-reply-pad-characters fq468-uart-framed-reply fq468-uart-step-frame
                            loghead signed-byte-p unsigned-byte-p))
           :do-not-induct t))
  :rule-classes nil)
