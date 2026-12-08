(in-package "SV")

(include-book "source-first-step-reply-effects" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))

; A released reply clock holds both the physical and the reference cache bits.

(defthmd s260-first-observed-port-is-a-pin
  (equal (s260-port-values (cons path rest) pre)
         (cons (s260-pin path pre) (s260-port-values rest pre)))
  :hints (("Goal" :in-theory (enable s260-port-values s260-pin))))

(defthmd s260-a-quiet-observer-sample-disables-each-cache-key-plane
  (b* ((prefix (s260-cache-key-plane addr plane)))
    (implies (and (s260-cache-address-p addr) (natp plane) (< plane 16)
                  (s260-zero-pins-p (s260-cancel-pre-paths) pre))
             (and (s260-plane-bank-controls-in-range prefix pre)
                  (not (s260-physical-plane-store-at-address prefix idx pre)))))
  :hints (("Goal" :do-not '(preprocess) :cases ((equal (car addr) :kc))
           :use (s260-cache-key-plane-and-offset-are-implemented)
           :in-theory (union-theories
               '(s260-plane-bank-controls-in-range s260-expected-cache-plane-inputs s260-physical-plane-store-at-address
                 s260-cache-plane-gate-inputs s260-cache-key-plane s260-plane-path s260-child-paths
                 s260-kv-field s260-kv-memory-unit s260-cache-write-enable-pin s260-cache-read-enable-pin
                 s260-first-observed-port-is-a-pin
                 s260-half-qualified-cache-enable (:e unsigned-byte-p) (:e bitp) (:e consp) (:e equal) (:e member-equal)
                 nth (:e zp) (:e binary-+) binary-append endp atom car-cons cdr-cons)
               (theory 's260-no-work-theory)))))

(defthmd s260-no-work-on-a-released-edge-preserves-the-cache-bit
  (b* ((fixed (s260-source-configuration))
       ((mv next pre &) (s260-instrumented-rise prior (list 1 rx) fixed))
       (prefix (s260-cache-key-plane addr plane)) (idx (s260-cache-key-offset addr)))
    (implies (and (bitp rx) (s260-cache-address-p addr) (natp plane) (< plane 16)
                  (s260-zero-pins-p (s260-cancel-pre-paths) pre))
             (equal (s260-saved-cache-bit prefix idx next)
                    (s260-saved-cache-bit prefix idx prior))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-cache-key-plane-and-offset-are-implemented
                 (:instance s260-a-quiet-observer-sample-disables-each-cache-key-plane
                   (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) (s260-source-configuration))))
                   (idx (s260-cache-key-offset addr)))
                 (:instance s260-saved-cache-bit-advances-by-the-physical-write
                   (prefix (s260-cache-key-plane addr plane)) (idx (s260-cache-key-offset addr))))
           :in-theory (theory 'minimal-theory))))

(defthmd s260-a-released-reference-reply-clock-preserves-the-cache-count-and-ram
  (b* (((mv next & &) (acl2::tp-cycle (list 1 rx) edge rom s)))
    (implies (acl2::tp-get :tx s)
             (and (equal (acl2::tp-get :cached next) (acl2::tp-get :cached s))
                  (equal (acl2::tp-get :ram next) (acl2::tp-get :ram s))
                  (equal (acl2::tp-get :tape next) (acl2::tp-get :tape s)))))
  :hints (("Goal" :in-theory (union-theories '(acl2::tp-cycle s260-reference-get-after-set
                (:e equal) (:e eql) eql mv-nth (:e zp) (:e binary-+) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-a-released-reply-clock-preserves-the-cache-bit-relation
  (b* ((fixed (s260-source-configuration)) (p (list 1 rx))
       ((mv next & &) (s260-instrumented-rise prior p fixed))
       ((mv ref & &) (acl2::tp-cycle p edge rom s)))
    (implies (and (bitp rx) (s260-cache-address-p addr) (natp plane) (< plane 16)
                  (s260-draining-reply-agrees prior fixed s g) (acl2::tp-get :tx s)
                  (s260-reply-engines-idle-p prior fixed))
             (iff (s260-cache-key-bit-agrees addr plane next ref)
                  (s260-cache-key-bit-agrees addr plane prior s))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-no-work-on-a-released-edge-preserves-the-cache-bit
                 s260-a-released-reference-reply-clock-preserves-the-cache-count-and-ram
                 (:instance s260-draining-a-reply-disables-all-work-and-leaves-the-engines-idle (fixed (s260-source-configuration))))
           :in-theory (union-theories '(s260-cache-key-bit-agrees s260-reference-cache-bit)
                                      (theory 'minimal-theory)))))

; Carry the per-bit cache relation through any prefix of a pending reply.

(defthmd s260-a-released-reply-pin-preserves-cache-and-draining-invariants
  (b* ((fixed (s260-source-configuration))
       ((mv next & &) (s260-instrumented-rise prior p fixed))
       ((mv ref & &) (acl2::tp-cycle p edge rom s)))
    (implies (and (true-listp p) (equal (len p) 2) (equal (car p) 1) (bitp (cadr p))
                  (s260-cache-address-p addr) (natp plane) (< plane 16)
                  (s260-draining-reply-agrees prior fixed s g) (acl2::tp-get :tx s)
                  (s260-reply-engines-idle-p prior fixed))
             (and (iff (s260-cache-key-bit-agrees addr plane next ref)
                       (s260-cache-key-bit-agrees addr plane prior s))
                  (s260-draining-reply-agrees next fixed ref (s260-advance-draining-reply-ghost g))
                  (s260-reply-engines-idle-p next fixed))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-binary-pin-is-a-pair
                 (:instance s260-a-released-reply-clock-preserves-the-cache-bit-relation (rx (cadr p)))
                 (:instance s260-released-reply-edge-agrees-on-the-entire-record
                   (rx (cadr p)) (fixed (s260-source-configuration)) (owner nil)))
           :in-theory (union-theories '((:e bitp)) (theory 'minimal-theory)))))

(defthmd s260-every-released-prefix-of-a-pending-reply-preserves-each-cache-bit-relation
  (b* ((fixed (s260-source-configuration))
       (after (s260-state-after-pins pins prior fixed))
       (ref (s260-reference-after-pins pins edge rom s)))
    (implies (and (acl2::tp-pins-p pins) (s260-released-inputs-p pins)
                  (s260-reference-has-a-pending-reply-on-each-edge-p pins edge rom s)
                  (s260-cache-address-p addr) (natp plane) (< plane 16)
                  (s260-draining-reply-agrees prior fixed s g) (s260-reply-engines-idle-p prior fixed))
             (iff (s260-cache-key-bit-agrees addr plane after ref)
                  (s260-cache-key-bit-agrees addr plane prior s))))
  :hints (("Goal" :induct (s260-pending-reply-drain-induct pins prior (s260-source-configuration) edge rom s g nil)
           :in-theory (union-theories '(s260-pending-reply-drain-induct endp atom) (theory 'minimal-theory)))
          ("Subgoal *1/2" :do-not '(preprocess)
           :use ((:instance s260-a-released-reply-pin-preserves-cache-and-draining-invariants (p (car pins))))
           :expand ((acl2::tp-pins-p pins) (s260-released-inputs-p pins)
                    (s260-reference-has-a-pending-reply-on-each-edge-p pins edge rom s)
                    (s260-state-after-pins pins prior (s260-source-configuration))
                    (s260-reference-after-pins pins edge rom s))
           :in-theory (union-theories '(endp atom car-cons cdr-cons iff) (theory 'minimal-theory)))
          ("Subgoal *1/1"
           :expand ((s260-state-after-pins pins prior (s260-source-configuration))
                    (s260-reference-after-pins pins edge rom s))
           :in-theory (union-theories '(endp atom) (theory 'minimal-theory)))))

; Derive the reply hypotheses at the first STEP completion from reset.

(defthmd s260-first-step-reply-preserves-the-committed-cache-relation
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (after (s260-state-after-pins compute launched fixed))
       (ref (s260-reference-after-pins compute origin rom running))
       (edge (+ origin (len compute)))
       (ending (s260-state-after-pins reply after fixed))
       (final (s260-reference-after-pins reply edge rom ref)))
    (implies (and (s260-first-run-origin-p history rx powerup launched running origin)
                  (s260-reference-running-input-p compute origin rom running)
                  (acl2::tp-get :tx ref)
                  (acl2::tp-pins-p reply) (s260-released-inputs-p reply) (<= (len reply) 11705)
                  (s260-cache-address-p addr) (natp plane) (< plane 16))
             (iff (s260-cache-key-bit-agrees addr plane ending final)
                  (s260-cache-key-bit-agrees addr plane after ref))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-first-run-needs-only-reference-running-inputs (pins compute))
                 (:instance s260-uninterrupted-first-step-completion-establishes-the-reply-draining-invariant (segment compute))
                 (:instance s260-iterative-engines-are-idle-at-the-start-of-the-first-step-reply (segment compute))
                 (:instance s260-the-reference-counts-all-and-only-reply-clocks
                   (pins reply) (edge (+ origin (len compute))) (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins compute origin (s260-trained-tensors) running)))
                 (:instance s260-every-released-prefix-of-a-pending-reply-preserves-each-cache-bit-relation
                   (pins reply) (edge (+ origin (len compute))) (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins compute origin (s260-trained-tensors) running))
                   (prior (s260-state-after-pins compute launched (s260-source-configuration)))
                   (g (s260-compute-ghost-after-pins compute launched (s260-source-configuration) origin
                         (s260-trained-tensors) running nil))))
           :in-theory (theory 'minimal-theory))))

(defthm stories260k-rtl-every-released-prefix-of-the-first-step-reply-preserves-the-committed-cache-relation
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (before (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
       (prior (s260-state-after-pins history (s260-post-reset-state powerup) fixed))
       (owner (1+ (len history))) (origin (1+ owner))
       ((mv launched & &) (s260-instrumented-rise prior (list 1 rx) fixed))
       ((mv running & &) (acl2::tp-cycle (list 1 rx) owner rom before))
       (after (s260-state-after-pins compute launched fixed))
       (ref (s260-reference-after-pins compute origin rom running))
       (edge (+ origin (len compute)))
       (ending (s260-state-after-pins reply after fixed))
       (final (s260-reference-after-pins reply edge rom ref)))
    (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset))
                  (equal (nth 1 (s260-nonrunning-actions before)) 1) (bitp rx)
                  (s260-reference-running-input-p compute origin rom running)
                  (acl2::tp-get :tx ref)
                  (acl2::tp-pins-p reply) (s260-released-inputs-p reply) (<= (len reply) 11705)
                  (s260-cache-address-p addr) (natp plane) (< plane 16))
             (iff (s260-cache-key-bit-agrees addr plane ending final)
                  (s260-cache-key-bit-agrees addr plane after ref))))
  :hints (("Goal" :do-not '(preprocess) :do-not-induct t
           :use ((:instance s260-first-step-reply-preserves-the-committed-cache-relation
                   (launched (mv-nth 0 (s260-instrumented-rise
                                        (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration))
                                        (list 1 rx) (s260-source-configuration))))
                   (running (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors)
                                        (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))
                   (origin (1+ (1+ (len history))))))
           :in-theory (union-theories '(s260-first-run-origin-p) (theory 'minimal-theory))))
  :rule-classes nil)
