(in-package "SV")
(include-book "source-sampled-core-observer-probes"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-core-instance"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-trained-weight-port" :dir :fit14-greedy-rtl
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/sv/svex/alist-thms" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defconst *s03-observed-rotary-do-path* '("core" "rotary_rom" . "DO"))
(defconst *s03-observed-rotary-cos-path* '("core" . "cos_q"))
(local (defconst *s03-observed-rotary-do-key* (make-svar :name *s03-observed-rotary-do-path*)))
(local (defconst *s03-observed-rotary-cos-key* (make-svar :name *s03-observed-rotary-cos-path*)))

(local (defconst *s03-observed-rotary-do-equation*
  (svex-lookup *s03-observed-rotary-do-key* *s03-extra-core-effect-probe-equations*)))
(local (defconst *s03-observed-rotary-cos-equation*
  (svex-lookup *s03-observed-rotary-cos-key* *s03-work-probe-equations*)))
(local (defconst *s03-observed-rotary-cropped-do-equation*
  (svex-call 'concat (list 16 *s03-observed-rotary-do-equation* 0))))

(local (defthm s03-the-exact-rotary-readback-probes-check-the-same-low-sixteen-bits
  (and (consp *s03-observed-rotary-do-equation*) (consp *s03-observed-rotary-cos-equation*)
       (s03-four-state-equal-p *s03-observed-rotary-cropped-do-equation* *s03-observed-rotary-cos-equation*))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-four-state-equal-p) (:e consp)) (theory 'minimal-theory))))
  :rule-classes nil))

(local (defthmd s03-rotary-output-cropping-evaluates-on-its-measured-raw-word
  (equal (svex-eval (svex-call 'concat (list 16 term 0)) env)
         (4vec-concat 16 (svex-eval term env) 0))
  :hints (("Goal"
           :in-theory (e/d (svex-eval-of-svex-call svex-apply 4veclist-nth-safe 4veclist-fix nth) (svex-eval))
           :do-not-induct t))))

(local (defthmd s03-the-core-observer-rotary-data-lane-projects-to-the-used-bypass-value
  (b* (((mv & pre post) (s03-work-edge env))
       ((mv & observed-post) (s03-core-effect-probe-pair env pre post)))
    (equal (4vec-concat 16 (s260-pin *s03-observed-rotary-do-path* observed-post) 0)
           (s260-pin *s03-observed-rotary-cos-path* post)))
  :hints (("Goal"
           :use (s03-the-exact-rotary-readback-probes-check-the-same-low-sixteen-bits
                 (:instance s03-four-state-equal-denotes (a *s03-observed-rotary-cropped-do-equation*)
                            (b *s03-observed-rotary-cos-equation*) (env (s03-engine-rising-env env)))
                 (:instance s03-rotary-output-cropping-evaluates-on-its-measured-raw-word
                            (term *s03-observed-rotary-do-equation*) (env (s03-engine-rising-env env))))
           :in-theory (union-theories '(s03-work-edge s03-core-effect-probe-pair s260-pin
                                        svex-env-lookup-of-append svex-env-boundp-of-svex-alist-eval
                                        svex-env-lookup-of-svex-alist-eval
                                        (:e svex-lookup) (:e svar) (:e svex-call) (:e zp)
                                        cons-equal car-cons cdr-cons mv-nth)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-monitor-signed-rotary-reading-uses-the-cropped-bypass-word
  (implies (and (4vec-p raw) (signed-byte-p 16 word) (equal (4vec-concat 16 raw 0) (loghead 16 word)))
    (equal (s260-pin-word raw 16 t) word))
  :hints (("Goal"
           :use ((:instance bitops::cancel-loghead-under-logext (m 16) (n 16) (x raw))
                 (:instance bitops::cancel-loghead-under-logext (m 16) (n 16) (x word)))
           :in-theory (e/d (s260-pin-word 4vec-part-select 4vec-zero-ext 4vec-concat
                            4vec-rsh 4vec-shift-core 4vec 4vec->upper 4vec->lower 2vec-p 2vec->val
                            acl2::logext-identity)
                           (bitops::cancel-loghead-under-logext))
           :do-not-induct t))))

(defthmd s03-the-physical-rotary-read-event-observes-the-same-signed-word-as-the-bypass
  (b* (((mv & pre post) (s03-work-edge env))
       ((mv & observed-post) (s03-core-effect-probe-pair env pre post)))
    (implies (and (signed-byte-p 16 word) (equal (s260-pin *s03-observed-rotary-cos-path* post) (loghead 16 word)))
      (equal (s260-pin-word (s260-pin *s03-observed-rotary-do-path* observed-post) 16 t) word)))
  :hints (("Goal"
           :use (s03-the-core-observer-rotary-data-lane-projects-to-the-used-bypass-value
                 (:instance s03-the-monitor-signed-rotary-reading-uses-the-cropped-bypass-word
                            (raw (s260-pin *s03-observed-rotary-do-path*
                                   (mv-nth 1 (s03-core-effect-probe-pair env (mv-nth 1 (s03-work-edge env))
                                                 (mv-nth 2 (s03-work-edge env))))))))
           :in-theory (union-theories '(s260-measured-word-is-four-state) (theory 'minimal-theory))
           :do-not-induct t)))
