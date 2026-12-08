(in-package "SV")

(include-book "source-next-step-launch" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))

; Preserve the physical tape through all commands with a valid cached prefix.

(defthmd s260-tape-word-after-a-released-command-with-cache
 (b* ((fixed (s260-source-configuration)) (pins (list 1 rx)) ((mv next & &) (s260-instrumented-rise prior pins fixed))
      (old (s260-physical-tape-word probe (s260-saved-tape prior fixed))) (a (s260-nonrunning-actions s)))
   (implies (and (bitp rx) (unsigned-byte-p 11 probe) (s260-command-state-with-cache-p prior fixed s g))
      (equal (s260-physical-tape-word probe (s260-saved-tape next fixed))
        (if (and (eql (car a) 1) (equal probe (len (acl2::tp-get :tape s)))) (acl2::tp-token (s260-nonrunning-frame s)) old))))
 :hints (("Goal" :do-not '(preprocess) :do-not-induct t
   :use ((:instance s260-tape-state-carried-between-rises (pins (list 1 rx)) (fixed (s260-source-configuration)))
         (:instance s260-tape-di-data-field (pins (list 1 rx)) (fixed (s260-source-configuration)))
         (:instance s260-parked-physical-write-pins (fixed (s260-source-configuration)))
         (:instance s260-physical-command-with-cache (fixed (s260-source-configuration)))
         (:instance stories260k-rtl-tape-preserves-every-other-word-and-returns-old-data-on-a-read (pins (list 1 rx)))
         s260-command-bounds-and-enables)
   :in-theory (union-theories '(s260-bit-pins-are-four-state (:e 4vec-p) s260-command-state-with-cache-p s260-parked-table-inputs-p
             car-cons cdr-cons) (theory 'minimal-theory)))))


(defthmd s260-released-command-with-cache-carries-known-tape-word
 (b* ((fixed (s260-source-configuration)) (p (list 1 rx))
      ((mv next & &) (s260-instrumented-rise prior p fixed)) ((mv ref & &) (acl2::tp-cycle p edge rom s)))
    (implies (and (unsigned-byte-p 11 probe) (bitp rx) (s260-command-state-with-cache-p prior fixed s g)
              (s260-known-tape-word-p probe prior s) (eql (nth 1 (s260-nonrunning-actions s)) 0))
       (s260-known-tape-word-p probe next ref)))
 :hints (("Goal" :do-not '(preprocess) :do-not-induct t
     :use (s260-tape-word-after-a-released-command-with-cache s260-reference-command-tape-update
           (:instance s260-sampled-command-with-cache (fixed (s260-source-configuration))))
     :in-theory (union-theories '(s260-known-tape-word-p s260-tape-after-command s260-nth-tape-with-appended-token
                    s260-command-state-with-cache-p s260-append-length-and-shape unsigned-byte-p integer-range-p natp nfix
                    (:type-prescription len) (:e len) (:e expt) (:e eql) car-cons cdr-cons)
                         (theory 'minimal-theory)))))


(defthmd s260-command-with-cache-carries-known-word-on-binary-pins
 (b* ((fixed (s260-source-configuration)) ((mv next & &) (s260-instrumented-rise prior p fixed))
      ((mv ref & &) (acl2::tp-cycle p edge rom s)))
   (implies (and (unsigned-byte-p 11 probe) (true-listp p) (equal (len p) 2) (bitp (car p)) (bitp (cadr p))
        (s260-command-state-with-cache-p prior fixed s g) (s260-known-tape-word-p probe prior s)
        (or (not (eql (car p) 1)) (eql (nth 1 (s260-nonrunning-actions s)) 0)))
        (s260-known-tape-word-p probe next ref)))
 :hints (("Goal" :cases ((equal (car p) 1)) :use (s260-binary-pin-is-a-pair
                    (:instance s260-released-command-with-cache-carries-known-tape-word (rx (cadr p)))
                    (:instance s260-reset-reference-cycle (rx (cadr p)) (state0 s)))
    :in-theory (union-theories '(s260-every-reset-clears-logical-tape mv-nth (:e zp) car-cons cdr-cons) (theory 'minimal-theory)))))


(defthmd s260-state-after-commands-with-cache-preserves-tape
 (implies (and (equal fixed (s260-source-configuration)) (unsigned-byte-p 11 probe) (acl2::tp-pins-p pins)
           (s260-before-accepted-step-p pins edge rom s) (s260-command-state-with-cache-p prior fixed s g)
           (s260-known-tape-word-p probe prior s))
   (s260-known-tape-word-p probe (s260-state-after-pins pins prior fixed) (s260-reference-after-pins pins edge rom s)))
 :hints (("Goal" :induct (s260-induct-before-step pins prior fixed edge rom s ghost g)
        :in-theory (union-theories '(s260-induct-before-step s260-before-accepted-step-p acl2::tp-pins-p s260-state-after-pins
             s260-reference-after-pins endp atom car-cons cdr-cons) (theory 'minimal-theory)))
        ("Subgoal *1/2" :use ((:instance s260-command-at-binary-pin-with-cache (p (car pins)))
                   (:instance s260-command-with-cache-carries-known-word-on-binary-pins (p (car pins))))
          :expand ((s260-before-accepted-step-p pins edge rom s) (acl2::tp-pins-p pins) (:free (f) (s260-state-after-pins pins prior f))
                (s260-reference-after-pins pins edge rom s))
          :in-theory (union-theories '(endp atom car-cons cdr-cons) (theory 'minimal-theory)))))

(defthmd s260-tape-remains-known-from-first-commit-through-the-command-prefix
  (b* ((fixed (s260-source-configuration)) (rom (s260-trained-tensors))
       (p (list 1 finish-rx)) (whole (append segment (list p)))
       (model (s260-reference-after-pins segment origin rom running))
       ((mv & & commit) (acl2::tp-cycle p (+ origin (len segment)) rom model))
       (after (s260-state-after-pins whole launched fixed))
       (ref (s260-reference-after-pins whole origin rom running))
       (edge (+ origin (len whole))))
    (implies (and (s260-first-run-origin-p history rx powerup launched running origin)
                  (true-listp segment) (bitp finish-rx) commit
                  (s260-reference-running-input-p whole origin rom running)
                  (acl2::tp-pins-p suffix) (s260-before-accepted-step-p suffix edge rom ref)
                  (unsigned-byte-p 11 probe))
             (s260-known-tape-word-p probe
               (s260-state-after-pins suffix after fixed)
               (s260-reference-after-pins suffix edge rom ref))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-first-commit-restores-the-command-state-with-a-populated-cache
                 (:instance s260-first-run-needs-only-reference-running-inputs
                   (pins (append segment (list (list 1 finish-rx)))))
                 s260-the-uninterrupted-first-step-commit-matches-the-tape-and-its-observed-write
                 (:instance s260-state-after-commands-with-cache-preserves-tape
                   (pins suffix) (fixed (s260-source-configuration)) (rom (s260-trained-tensors))
                   (edge (+ origin (len (append segment (list (list 1 finish-rx))))))
                   (prior (s260-state-after-pins (append segment (list (list 1 finish-rx)))
                                                launched (s260-source-configuration)))
                   (s (s260-reference-after-pins (append segment (list (list 1 finish-rx)))
                                                origin (s260-trained-tensors) running))
                   (g (s260-compute-ghost-after-pins (append segment (list (list 1 finish-rx)))
                         launched (s260-source-configuration) origin (s260-trained-tensors) running nil))))
           :in-theory (union-theories '(s260-exp-state-after-the-appended-pin s260-exp-reference-after-the-appended-pin)
                                      (theory 'minimal-theory)))))

; Follow the serial state and the actual RAM fetch of the first uncached token.

(defthmd s260-parser-after-warm-launch-is-at-index-zero
 (let* ((p (list 1 rx)) (next (mv-nth 0 (s260-instrumented-rise prior p fixed))))
  (implies (and (bitp rx) (s260-command-state-with-cache-p prior fixed s g) (eql (nth 1 (s260-nonrunning-actions s)) 1))
     (equal (nth 0 (cadr (s260-saved-front next fixed))) 0)))
 :hints (("Goal" :use (s260-sampled-command-with-cache s260-nonrunning-facts-at-launch s260-start-empties-reference-packet
                (:instance s260-empty-prefix-means-index-zero (f (s260-saved-front (mv-nth 0 (s260-service-rise prior (list 1 rx) fixed)) fixed))))
      :in-theory (union-theories '(s260-same-service-state) (theory 'minimal-theory)))))
(defthmd s260-tx-idle-at-warm-launch
 (b* (((mv next & &) (s260-instrumented-rise prior (list 1 rx) fixed)))
  (implies (and (bitp rx) (s260-command-state-with-cache-p prior fixed s g) (eql (nth 1 (s260-nonrunning-actions s)) 1))
      (s14-idle-transmitterp (s260-saved-transmitter next fixed))))
 :hints (("Goal" :use (s260-transmitter-after-command-with-cache s260-nonrunning-facts-at-launch s260-no-packet-while-already-transmitting
          (:instance s260-empty-serializer-view-is-idle (s (s260-saved-transmitter (mv-nth 0 (s260-instrumented-rise prior (list 1 rx) fixed)) fixed))
                    (g (s260-next-command-ghost prior rx fixed g))))
      :in-theory (union-theories '(s260-reply-after-command (:e consp) (:e equal)) (theory 'minimal-theory)))))

(defthmd s260-warm-launch-preserves-every-known-tape-word
  (b* ((fixed (s260-source-configuration))
       ((mv next & &) (s260-instrumented-rise prior (list 1 rx) fixed))
       ((mv model & &) (acl2::tp-cycle (list 1 rx) edge rom s)))
    (implies (and (bitp rx) (s260-command-state-with-cache-p prior fixed s g)
                  (equal (nth 1 (s260-nonrunning-actions s)) 1)
                  (unsigned-byte-p 11 probe) (s260-known-tape-word-p probe prior s))
             (s260-known-tape-word-p probe next model)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-tape-word-after-a-released-command-with-cache
                 s260-nonrunning-facts-at-launch s260-reference-launch-tape-and-serial-prefix)
           :in-theory (union-theories '(s260-command-state-with-cache-p s260-known-tape-word-p (:e eql) (:e equal))
                                      (theory 'minimal-theory)))))

(defthmd s260-seven-bit-address-is-also-an-eleven-bit-address
  (implies (unsigned-byte-p 7 i) (unsigned-byte-p 11 i))
  :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p))))

(defthmd s260-warm-fetch-cursor-fields
  (implies (equal cursor (list 1 0 0 0 0 0 0 0 first last))
           (and (equal (nth 2 cursor) 0)
                (equal (nth 8 cursor) first)
                (equal (nth 9 cursor) last)))
  :hints (("Goal" :in-theory (enable nth))))

(defthmd s260-a-warm-launch-can-take-its-first-released-fetch-clock
  (b* (((mv next & &) (s260-instrumented-rise prior (list 1 rx) fixed))
       ((mv & pre &) (s260-service-rise next (list 1 fetch-rx) fixed))
       ((mv model & &) (acl2::tp-cycle (list 1 rx) edge rom s)))
    (implies (and (bitp fetch-rx)
                  (s260-core-matches-running-model next fixed model rom)
                  (equal (nth 0 (cadr (s260-saved-front next fixed))) 0)
                  (equal (acl2::tp-get :age model) 0))
             (s260-compute-edge-permitted-p pre)))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-released-clock-after-empty-parser-has-clear-low
                   (rx fetch-rx) (prior (mv-nth 0 (s260-instrumented-rise prior (list 1 rx) fixed))))
                 (:instance s260-same-command-contact
                   (path "clear") (pins (list 1 fetch-rx))
                   (prior (mv-nth 0 (s260-instrumented-rise prior (list 1 rx) fixed))))
                 (:instance s260-every-uncancelled-fetch-and-wait-clock-is-fault-free
                   (rx fetch-rx) (prior (mv-nth 0 (s260-instrumented-rise prior (list 1 rx) fixed)))
                   (s (mv-nth 0 (acl2::tp-cycle (list 1 rx) edge rom s)))))
           :in-theory (union-theories '((:e member-equal) (:e s260-original-name-p))
                                      (theory 'minimal-theory)))))

(defthmd s260-the-first-fetch-follows-the-exact-warm-cursor
  (b* ((fixed (s260-source-configuration)) (q (s260-saved-cursor next fixed))
       ((mv & pre post) (s260-instrumented-rise next (list 1 fetch-rx) fixed))
       ((mv & service &) (s260-service-rise next (list 1 fetch-rx) fixed)))
    (implies (and (bitp fetch-rx) (s260-core-matches-running-model next fixed model rom)
                  (s260-compute-edge-permitted-p service)
                  (equal (acl2::tp-get :age model) 0)
                  (equal q (list 1 0 0 0 0 0 0 0 cached (1- (len (acl2::tp-get :tape model)))))
                  (s260-known-tape-word-p cached next model))
             (and (equal (s260-pin '("tape_ram" . "CEB") pre) 1)
                  (equal (s260-core-pin "tape_addr" pre) cached)
                  (equal (s260-core-pin "tape_data" post) (nth cached (acl2::tp-get :tape model))))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-warm-fetch-cursor-fields
                   (cursor (s260-saved-cursor next (s260-source-configuration)))
                   (first cached) (last (1- (len (acl2::tp-get :tape model)))))
                 (:instance s260-a-permitted-running-copy-fetch-loads-the-current-word
                   (rx fetch-rx) (prior next) (s model)))
           :in-theory (union-theories '(s260-last-position-agrees-with-tape
                         (:type-prescription len) acl2::fold-consts-in-+ unicity-of-0 fix)
                                      (theory 'minimal-theory)))))

(defthmd s260-warm-launch-fetches-the-uncached-token-from-its-physical-address
  (b* ((fixed (s260-source-configuration))
       ((mv next & &) (s260-instrumented-rise prior (list 1 rx) fixed))
       ((mv model & &) (acl2::tp-cycle (list 1 rx) edge rom s))
       ((mv & pre post) (s260-instrumented-rise next (list 1 fetch-rx) fixed))
       (cached (nfix (acl2::tp-get :cached s))))
    (implies (and (bitp rx) (bitp fetch-rx) (s260-command-state-with-cache-p prior fixed s g)
                  (s260-command-has-an-uncached-token-unless-empty s)
                  (s260-binding-agrees-p *s260-saved-core-fault-zero* prior)
                  (equal (nth 1 (s260-nonrunning-actions s)) 1)
                  (s260-known-tape-word-p cached prior s))
             (and (equal (s260-pin '("tape_ram" . "CEB") pre) 1)
                  (equal (s260-core-pin "tape_addr" pre) cached)
                  (equal (s260-core-pin "tape_data" post) (nth cached (acl2::tp-get :tape model))))))
  :hints (("Goal" :do-not '(preprocess eliminate-destructors generalize fertilize)
           :do-not-induct t
           :use ((:instance s260-warm-launch-aligns-the-physical-controller-and-reference-plan (fixed (s260-source-configuration)))
                 (:instance s260-warm-step-loads-the-complete-reference-cursor (fixed (s260-source-configuration)))
                 (:instance s260-parser-after-warm-launch-is-at-index-zero (fixed (s260-source-configuration)))
                 (:instance s260-warm-launch-samples-the-reference-position-limits (fixed (s260-source-configuration)))
                 (:instance s260-seven-bit-address-is-also-an-eleven-bit-address (i (nfix (acl2::tp-get :cached s))))
                 (:instance s260-warm-launch-preserves-every-known-tape-word (probe (nfix (acl2::tp-get :cached s))))
                 s260-reference-launch-tape-and-serial-prefix
                 (:instance s260-a-warm-launch-can-take-its-first-released-fetch-clock (fixed (s260-source-configuration)))
                 (:instance s260-the-first-fetch-follows-the-exact-warm-cursor
                   (cached (nfix (acl2::tp-get :cached s)))
                   (next (mv-nth 0 (s260-instrumented-rise prior (list 1 rx) (s260-source-configuration))))
                   (model (mv-nth 0 (acl2::tp-cycle (list 1 rx) edge rom s)))))
           :in-theory (union-theories '(s260-command-state-with-cache-p eql (:e equal))
                                      (theory 'minimal-theory)))))

(defthmd s260-matched-front-and-idle-uart-at-a-warm-launch
 (b* ((p (list 1 rx)) ((mv ref & &) (acl2::tp-cycle p edge rom s)) ((mv next & &) (s260-instrumented-rise prior p fixed)))
  (implies (and (bitp rx) (s260-command-state-with-cache-p prior fixed s g) (eql (nth 1 (s260-nonrunning-actions s)) 1))
      (s260-matched-serial-state next fixed ref nil)))
 :hints (("Goal" :do-not '(preprocess) :use (s260-sampled-command-with-cache s260-reference-launch-serial-view
            s260-reference-at-launch-is-quiet s260-tx-idle-at-warm-launch)
   :in-theory (union-theories '(s260-same-service-state s260-matched-serial-state s260-command-state-with-cache-p s14-ghost-agrees (:e s14-ghost-valid) (:e s14-ghost-view)) (theory 'minimal-theory)))))

(defthmd s260-next-step-fetches-from-the-established-tape-and-serial-state
  (b* ((fixed (s260-source-configuration)) (rom (s260-trained-tensors))
       (p (list 1 finish-rx)) (whole (append segment (list p)))
       (model (s260-reference-after-pins segment origin rom running))
       ((mv & & commit) (acl2::tp-cycle p (+ origin (len segment)) rom model))
       (after (s260-state-after-pins whole launched fixed))
       (ref (s260-reference-after-pins whole origin rom running))
       (edge (+ origin (len whole)))
       (before-next (s260-state-after-pins suffix after fixed))
       (model-next (s260-reference-after-pins suffix edge rom ref))
       (launch-edge (+ edge (len suffix)))
       (launch-pin (list 1 next-rx))
       ((mv next & &) (s260-instrumented-rise before-next launch-pin fixed))
       ((mv next-model & &) (acl2::tp-cycle launch-pin launch-edge rom model-next))
       ((mv & pre post) (s260-instrumented-rise next (list 1 fetch-rx) fixed))
       (cached (nfix (acl2::tp-get :cached model-next))))
    (implies (and (s260-first-run-origin-p history rx powerup launched running origin)
                  (true-listp segment) (bitp finish-rx) commit
                  (s260-reference-running-input-p whole origin rom running)
                  (acl2::tp-pins-p suffix) (s260-before-accepted-step-p suffix edge rom ref)
                  (bitp next-rx) (bitp fetch-rx) (equal (nth 1 (s260-nonrunning-actions model-next)) 1))
             (and (s260-matched-serial-state next fixed next-model nil)
                  (equal (s260-pin '("tape_ram" . "CEB") pre) 1)
                  (equal (s260-core-pin "tape_addr" pre) cached)
                  (equal (s260-core-pin "tape_data" post)
                         (nth cached (acl2::tp-get :tape next-model))))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-next-command-prefix-establishes-the-warm-launch-context
                 (:instance s260-tape-remains-known-from-first-commit-through-the-command-prefix
                   (probe
                    (nfix (acl2::tp-get :cached
                            (s260-reference-after-pins suffix (+ origin (len (append segment (list (list 1 finish-rx)))))
                              (s260-trained-tensors) (s260-reference-after-pins (append segment (list (list 1 finish-rx)))
                                                         origin (s260-trained-tensors) running))))))
                 (:instance s260-matched-front-and-idle-uart-at-a-warm-launch
                   (fixed (s260-source-configuration)) (rom (s260-trained-tensors)) (rx next-rx)
                   (edge (+ (+ origin (len (append segment (list (list 1 finish-rx))))) (len suffix)))
                   (prior (s260-state-after-pins suffix
                           (s260-state-after-pins (append segment (list (list 1 finish-rx))) launched (s260-source-configuration))
                           (s260-source-configuration)))
                   (s (s260-reference-after-pins suffix (+ origin (len (append segment (list (list 1 finish-rx)))))
                         (s260-trained-tensors) (s260-reference-after-pins (append segment (list (list 1 finish-rx)))
                                                    origin (s260-trained-tensors) running)))
                   (g (s260-serializer-after-pins suffix
                         (s260-state-after-pins (append segment (list (list 1 finish-rx))) launched (s260-source-configuration))
                         (s260-source-configuration)
                         (s260-compute-ghost-after-pins (append segment (list (list 1 finish-rx)))
                           launched (s260-source-configuration) origin (s260-trained-tensors) running nil))))
                 (:instance s260-warm-launch-fetches-the-uncached-token-from-its-physical-address
                   (rom (s260-trained-tensors)) (rx next-rx)
                   (edge (+ (+ origin (len (append segment (list (list 1 finish-rx))))) (len suffix)))
                   (prior (s260-state-after-pins suffix
                           (s260-state-after-pins (append segment (list (list 1 finish-rx))) launched (s260-source-configuration))
                           (s260-source-configuration)))
                   (s (s260-reference-after-pins suffix (+ origin (len (append segment (list (list 1 finish-rx)))))
                         (s260-trained-tensors) (s260-reference-after-pins (append segment (list (list 1 finish-rx)))
                                                    origin (s260-trained-tensors) running)))
                   (g (s260-serializer-after-pins suffix
                         (s260-state-after-pins (append segment (list (list 1 finish-rx))) launched (s260-source-configuration))
                         (s260-source-configuration)
                         (s260-compute-ghost-after-pins (append segment (list (list 1 finish-rx)))
                           launched (s260-source-configuration) origin (s260-trained-tensors) running nil)))))
           :in-theory (union-theories '(s260-command-state-with-cache-p unsigned-byte-p integer-range-p
                         (:e expt) (:type-prescription nfix) (:type-prescription len))
                                      (theory 'minimal-theory)))))

(defthm stories260k-rtl-the-next-accepted-step-fetches-the-first-uncached-token
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (first-pin (list 1 rx)) (finish-pin (list 1 finish-rx)) (next-pin (list 1 next-rx))
       (before (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
       (owner (1+ (len history))) (origin (1+ owner))
       ((mv running & &) (acl2::tp-cycle first-pin owner rom before))
       (whole (append segment (list finish-pin)))
       (model (s260-reference-after-pins segment origin rom running))
       ((mv & & commit) (acl2::tp-cycle finish-pin (+ origin (len segment)) rom model))
       (completed (s260-reference-after-pins whole origin rom running))
       (edge (+ origin (len whole)))
       (model-next (s260-reference-after-pins suffix edge rom completed))
       (launch-edge (+ edge (len suffix)))
       (prefix (append history (cons first-pin (append whole suffix))))
       (prior (s260-state-after-pins prefix (s260-post-reset-state powerup) fixed))
       ((mv next & &) (s260-instrumented-rise prior next-pin fixed))
       ((mv next-model & &) (acl2::tp-cycle next-pin launch-edge rom model-next))
       ((mv & pre post) (s260-instrumented-rise next (list 1 fetch-rx) fixed))
       (cached (nfix (acl2::tp-get :cached model-next))))
    (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset))
                  (equal (nth 1 (s260-nonrunning-actions before)) 1) (bitp rx)
                  (true-listp segment) (bitp finish-rx) commit
                  (s260-reference-running-input-p whole origin rom running)
                  (acl2::tp-pins-p suffix) (s260-before-accepted-step-p suffix edge rom completed)
                  (bitp next-rx) (bitp fetch-rx) (equal (nth 1 (s260-nonrunning-actions model-next)) 1))
             (and (s260-matched-serial-state next fixed next-model nil)
                  (equal (s260-pin '("tape_ram" . "CEB") pre) 1)
                  (equal (s260-core-pin "tape_addr" pre) cached)
                  (equal (s260-core-pin "tape_data" post)
                         (nth cached (acl2::tp-get :tape next-model))))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-next-step-fetches-from-the-established-tape-and-serial-state
                   (launched (mv-nth 0 (s260-instrumented-rise
                                       (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration))
                                       (list 1 rx) (s260-source-configuration))))
                   (running (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors)
                                                     (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))
                   (origin (1+ (1+ (len history))))))
           :expand ((:free (q f seg) (s260-state-after-pins (cons (list 1 rx) seg) q f)))
           :in-theory (union-theories '(s260-first-run-origin-p s260-exp-state-after-pins-appends
                          endp atom car-cons cdr-cons)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
