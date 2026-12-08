(in-package "SV")

(include-book "source-tape-command-history" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund s260-before-fetch-zeros () '(((:var ("core" . "fault") . 1) . 0) ((:var ("core" . "pc") . 1) . 0)
   ((:var ("core" . "age") . 1) . 0) ((:var ("core" . "pos") . 1) . 0) ((:var "cached" . 1) . 0)))
(defund s260-before-fetch-inputs () (append (s260-parked-inputs) (s260-before-fetch-zeros)))
(defund s260-first-fetch-bits () (cons '((:var "busy" . 1) . 1) (s260-before-fetch-zeros)))
(defund s260-first-fetch-inputs () (append '(("clk" . 0) ("rst_n" . 1)) (s260-first-fetch-bits)))
(defthmd s260-first-cursor-checked
 (and (s260-next-bits-okp (s260-before-fetch-zeros) *s260-reset-low-pins* (car (s260-machine)))
      (s260-next-bits-okp (s260-before-fetch-zeros) (s260-before-fetch-inputs) (car (s260-machine)))
      (s260-internal-keys-p (s260-before-fetch-zeros)) (s260-internal-keys-p (s260-first-fetch-bits))
      (true-listp (s260-parked-inputs))
      (s260-projected-circuit-okp '(("tape_ram" . "CEB") ("core" . "tape_addr"))
         '("clear") '("c") '((concat 1 (bitnot "c") 0) 0) (s260-instrumented-ports) (s260-first-fetch-inputs)))
 :hints (("Goal" :in-theory (union-theories '((:e s260-next-bits-okp) (:e s260-before-fetch-zeros) (:e s260-before-fetch-inputs)
        (:e s260-first-fetch-inputs) (:e s260-first-fetch-bits) (:e s260-machine) (:e car) (:e s260-internal-keys-p)
        (:e s260-parked-inputs) (:e true-listp) (:e s260-projected-circuit-okp) (:e s260-instrumented-ports)) (theory 'minimal-theory)))))
(defthmd s260-first-cursor-after-reset
  (implies (4vec-p rx)
    (s260-binding-agrees-p (s260-before-fetch-zeros) (mv-nth 0 (s260-instrumented-rise prior (list 0 rx) fixed))))
  :hints (("Goal" :use (s260-first-cursor-checked s260-low-driving-agrees
        (:instance s260-next-bits-follow (bits (s260-before-fetch-zeros)) (next (car (s260-machine))) (rst 0) (bindings *s260-reset-low-pins*)))
     :in-theory (union-theories '(s260-instrumented-rise mv-nth (:e zp) (:e 4vec-p) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-first-cursor-after-command
  (implies (and (4vec-p rx) (s260-binding-agrees-p (s260-parked-bits) prior) (s260-binding-agrees-p (s260-before-fetch-zeros) prior))
    (s260-binding-agrees-p (s260-before-fetch-zeros) (mv-nth 0 (s260-instrumented-rise prior (list 1 rx) fixed))))
  :hints (("Goal" :use (s260-first-cursor-checked s260-parked-sample-bindings
        (:instance s260-internal-bindings-see-prior (bits (s260-before-fetch-zeros)) (level 0) (rst 1))
        (:instance s260-next-bits-follow (bits (s260-before-fetch-zeros)) (next (car (s260-machine))) (rst 1) (bindings (s260-before-fetch-inputs))))
     :in-theory (union-theories '(s260-before-fetch-inputs s260-identity-bindings-append
              s260-instrumented-rise mv-nth (:e zp) (:e 4vec-p) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-first-fetch-control-equations
  (b* ((pins (list 1 rx)) ((mv & pre &) (s260-instrumented-rise prior pins fixed)))
    (implies (s260-binding-agrees-p (s260-first-fetch-bits) prior)
       (equal (s260-port-values '(("tape_ram" . "CEB") ("core" . "tape_addr")) pre)
              (svexlist-eval '((concat 1 (bitnot "c") 0) 0) (pairlis$ '("c") (s260-port-values '("clear") pre))))))
 :hints (("Goal" :use (s260-first-cursor-checked
        (:instance s260-internal-bindings-see-prior (bits (s260-first-fetch-bits)) (level 0) (rst 1))
        (:instance s260-driving-released-low-clock (before prior))
        (:instance s260-projected-circuit-denotes (outputs '(("tape_ram" . "CEB") ("core" . "tape_addr"))) (inputs '("clear")) (locals '("c"))
                  (exprs '((concat 1 (bitnot "c") 0) 0)) (table (s260-instrumented-ports)) (pins (s260-first-fetch-inputs))
                  (env (s260-driving-env prior 0 1 rx fixed))))
        :in-theory (union-theories '(s260-first-fetch-inputs s260-identity-bindings-append (:e true-listp)
               s260-instrumented-rise mv-nth (:e zp) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-first-fetch-port-projection
  (implies (equal (s260-pin "clear" pre) 0)
    (equal (svexlist-eval '((concat 1 (bitnot "c") 0) 0) (pairlis$ '("c") (s260-port-values '("clear") pre))) '(1 0)))
 :hints (("Goal" :in-theory (enable s260-port-values s260-pin svexlist-eval svex-eval svex-apply svex-env-lookup))))
(defthmd s260-first-fetch-paths
 (equal (s260-port-values '(("tape_ram" . "CEB") ("core" . "tape_addr")) pre)
        (list (s260-pin '("tape_ram" . "CEB") pre) (s260-pin '("core" . "tape_addr") pre)))
 :hints (("Goal" :in-theory (enable s260-port-values s260-pin))))

(defthmd s260-accepted-step-is-a-frame
 (let ((a (s260-reference-actions frame 0 0 n)))
   (implies (eql (nth 1 a) 1)
    (and (consp frame) (< 0 n) (<= n 128) (equal (car a) 0) (equal (nth 2 a) 0) (equal (nth 3 a) 0))))
 :hints (("Goal" :in-theory (e/d (s260-reference-actions s260-packet-kind-p acl2::tp-kind)
              (acl2::tp-token acl2::tp-crc acl2::tp-crc-bits)))))
(defthmd s260-nonrunning-facts-at-launch
 (implies (eql (nth 1 (s260-nonrunning-actions s)) 1)
      (and (consp (s260-nonrunning-frame s)) (< 0 (len (acl2::tp-get :tape s)))
           (equal (car (s260-nonrunning-actions s)) 0) (equal (nth 2 (s260-nonrunning-actions s)) 0)
           (equal (nth 3 (s260-nonrunning-actions s)) 0)))
 :hints (("Goal" :use ((:instance s260-accepted-step-is-a-frame (n (len (acl2::tp-get :tape s))) (frame (s260-nonrunning-frame s)))) :in-theory (union-theories '(s260-nonrunning-actions) (theory 'minimal-theory)))))
(defthmd s260-start-empties-reference-packet
 (implies (consp (s260-nonrunning-frame s))
  (equal (cadr (cadr (s14-ref-clear-step (s260-nonrunning-view s) (s260-nonrunning-inputs rx s)))) nil))
 :hints (("Goal" :use ((:instance s260-returned-frame-empties-prefix (byte (and (not (acl2::tp-get :tx s)) (nth 6 (acl2::tp-get :rx s))))
                     (partial (acl2::tp-get :partial s))))
   :in-theory (union-theories '(s14-ref-clear-step s260-nonrunning-view s260-nonrunning-inputs s260-nonrunning-frame
                s260-packet-has-two-values mv-nth (:e zp) (:e binary-+) (:e eql) car-cons cdr-cons nth) (theory 'minimal-theory)))))
(defthmd s260-empty-prefix-means-index-zero
 (implies (and (s14-frontp f) (not (cadr (s14-front-view f)))) (equal (nth 0 (cadr f)) 0))
 :hints (("Goal" :in-theory (e/d (s14-frontp s14-front-view s14-decoded-prefix s14-prefix s14-parserp s14-parser-valid
                         unsigned-byte-p integer-range-p) (acl2::tp-crc s14-rxp s14-canonical-rx s14-rx-decode)))))
(defthmd s260-parser-after-launch-is-at-index-zero
 (let* ((p (list 1 rx)) (next (mv-nth 0 (s260-instrumented-rise prior p fixed))))
  (implies (and (bitp rx) (s260-command-invariant prior fixed s g) (eql (nth 1 (s260-nonrunning-actions s)) 1))
     (equal (nth 0 (cadr (s260-saved-front next fixed))) 0)))
 :hints (("Goal" :use (s260-sampled-command-from-invariant s260-nonrunning-facts-at-launch s260-start-empties-reference-packet
                (:instance s260-empty-prefix-means-index-zero (f (s260-saved-front (mv-nth 0 (s260-service-rise prior (list 1 rx) fixed)) fixed))))
      :in-theory (union-theories '(s260-same-service-state) (theory 'minimal-theory)))))
(defthmd s260-index-in-parser-env
 (equal (svex-env-lookup "rx_index" (s14-front-env f i)) (4vec-fix (nth 0 (cadr f))))
 :hints (("Goal" :in-theory (enable s14-front-env s14-parser-env svex-env-lookup))))
(defthmd s260-empty-parser-does-not-clear
 (implies (equal (nth 0 (cadr f)) 0) (equal (car (s14-clear-step f i)) 0))
 :hints (("Goal" :use ((:instance s260-normalize-tape-preserves-value (x *s14-clear-eq*) (env (s14-front-env f i)) (bindings '(("rx_index" . 0)))))
  :in-theory (union-theories '(s14-clear-step s260-index-in-parser-env s260-binding-agrees-p
        (:e s260-normalize-tape) (:e 4vec-fix) (:e svar-p) (:e consp) (:e integerp) (:e car) (:e cdr)
        (:e s260-binding-agrees-p) s260-integer-svex-eval return-last car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-released-clock-after-empty-parser-has-clear-low
 (b* ((p (list 1 rx)) ((mv & pre &) (s260-instrumented-rise prior p fixed)))
  (implies (and (bitp rx) (equal (nth 0 (cadr (s260-saved-front prior fixed))) 0))
     (equal (s260-pin "clear" pre) 0)))
 :hints (("Goal" :use ((:instance s260-carry-front (pins (list 1 rx))) (:instance s260-actual-front-step (pins (list 1 rx)))
         (:instance s260-empty-parser-does-not-clear (f (s260-front-sample (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))))
                    (i (s260-front-input (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))))))
     :in-theory (union-theories '(s260-same-command-contact (:e s260-original-name-p) (:e bitp) car-cons cdr-cons) (theory 'minimal-theory)))))

(defthmd s260-asserted-busy-and-first-cursor
 (implies (and (equal (car (s260-key-values (strip-cars (s260-parked-bits)) env)) 1)
               (s260-binding-agrees-p (s260-before-fetch-zeros) env))
          (s260-binding-agrees-p (s260-first-fetch-bits) env))
 :hints (("Goal" :in-theory (union-theories '(s260-first-fetch-bits s260-key-values s260-binding-agrees-p (:e s260-parked-bits)
              (:e strip-cars) (:e car) (:e cdr) (:e consp) (:e integerp) (:e svar-p) endp atom car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-accepted-launch-establishes-first-cursor
 (let ((next (mv-nth 0 (s260-instrumented-rise prior (list 1 rx) fixed))))
  (implies (and (bitp rx) (s260-command-invariant prior fixed s g) (s260-binding-agrees-p (s260-before-fetch-zeros) prior)
           (eql (nth 1 (s260-nonrunning-actions s)) 1))
    (s260-binding-agrees-p (s260-first-fetch-bits) next)))
 :hints (("Goal" :do-not '(preprocess) :use (s260-parked-controls-after-rise s260-first-cursor-after-command
        s260-parked-physical-command s260-nonrunning-facts-at-launch
        (:instance s260-asserted-busy-and-first-cursor (env (mv-nth 0 (s260-instrumented-rise prior (list 1 rx) fixed)))))
     :in-theory (union-theories '(s260-command-invariant s260-bit-pins-are-four-state (:e 4vec-?*) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-first-fetch-reads-saved-head
 (b* ((fixed (s260-source-configuration)) (pins (list 1 rx)) ((mv & pre post) (s260-instrumented-rise prior pins fixed)))
   (implies (and (bitp rx) (s260-binding-agrees-p (s260-first-fetch-bits) prior) (equal (nth 0 (cadr (s260-saved-front prior fixed))) 0))
      (and (equal (s260-pin '("tape_ram" . "CEB") pre) 1) (equal (s260-pin '("core" . "tape_addr") pre) 0)
           (equal (s260-pin '("core" . "tape_data") post) (s260-physical-tape-word 0 (s260-saved-tape prior fixed))))))
 :hints (("Goal" :do-not '(preprocess) :use ((:instance s260-first-fetch-control-equations (fixed (s260-source-configuration)))
           (:instance s260-first-fetch-port-projection (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) (s260-source-configuration)))))
           (:instance s260-released-clock-after-empty-parser-has-clear-low (fixed (s260-source-configuration)))
           (:instance s260-tape-state-carried-between-rises (pins (list 1 rx)) (fixed (s260-source-configuration)))
           (:instance stories260k-rtl-tape-preserves-every-other-word-and-returns-old-data-on-a-read (pins (list 1 rx))))
       :in-theory (union-theories '(s260-first-fetch-paths s260-bit-pins-are-four-state (:e 4vec-p) (:e unsigned-byte-p) (:e bitp)
                  cons-equal car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-accepted-step-reads-first-appended-token
 (b* ((fixed (s260-source-configuration)) ((mv launched & &) (s260-instrumented-rise prior (list 1 launch-rx) fixed))
      ((mv & pre post) (s260-instrumented-rise launched (list 1 fetch-rx) fixed)))
  (implies (and (bitp launch-rx) (bitp fetch-rx) (s260-command-invariant prior fixed s g)
        (s260-binding-agrees-p (s260-before-fetch-zeros) prior) (s260-known-tape-word-p 0 prior s)
        (eql (nth 1 (s260-nonrunning-actions s)) 1))
     (and (equal (s260-pin '("tape_ram" . "CEB") pre) 1) (equal (s260-pin '("core" . "tape_addr") pre) 0)
          (equal (s260-pin '("core" . "tape_data") post) (car (acl2::tp-get :tape s))))))
 :hints (("Goal" :do-not '(preprocess) :use ((:instance s260-accepted-launch-establishes-first-cursor (fixed (s260-source-configuration)) (rx launch-rx))
      (:instance s260-parser-after-launch-is-at-index-zero (fixed (s260-source-configuration)) (rx launch-rx))
      (:instance s260-tape-word-after-a-released-command (probe 0) (rx launch-rx))
      (:instance s260-first-fetch-reads-saved-head (rx fetch-rx) (prior (mv-nth 0 (s260-instrumented-rise prior (list 1 launch-rx) (s260-source-configuration)))))
      s260-nonrunning-facts-at-launch)
    :in-theory (union-theories '(s260-known-tape-word-p nth (:e nfix) (:e natp) (:e unsigned-byte-p) (:e zp)
                (:e bitp) (:e equal) (:e cdr) car-cons cdr-cons) (theory 'minimal-theory)))))

(defthmd s260-before-fetch-zeros-at-any-command-pin
 (b* (((mv next & &) (s260-instrumented-rise prior p fixed)))
   (implies (and (true-listp p) (equal (len p) 2) (bitp (car p)) (bitp (cadr p))
              (s260-binding-agrees-p (s260-parked-bits) prior) (s260-binding-agrees-p (s260-before-fetch-zeros) prior))
      (s260-binding-agrees-p (s260-before-fetch-zeros) next)))
 :hints (("Goal" :cases ((equal (car p) 1)) :use (s260-binary-pin-is-a-pair
        (:instance s260-first-cursor-after-command (rx (cadr p))) (:instance s260-first-cursor-after-reset (rx (cadr p))))
    :in-theory (union-theories '(s260-bit-pins-are-four-state) (theory 'minimal-theory)))))
(defun s260-serializer-after-pins (pins prior fixed g)
 (if (endp pins) g
   (b* (((mv next & &) (s260-instrumented-rise prior (car pins) fixed)))
      (s260-serializer-after-pins (cdr pins) next fixed (s260-ghost-after-command-pin (car pins) prior fixed g)))))
(defthmd s260-launch-context-after-command-prefix
 (b* ((state1 (s260-state-after-pins pins prior fixed)) (ref (s260-reference-after-pins pins edge rom s))
      (g1 (s260-serializer-after-pins pins prior fixed g)))
   (implies (and (acl2::tp-pins-p pins) (s260-before-accepted-step-p pins edge rom s)
           (s260-command-invariant prior fixed s g) (s260-binding-agrees-p (s260-before-fetch-zeros) prior))
      (and (s260-command-invariant state1 fixed ref g1) (s260-binding-agrees-p (s260-before-fetch-zeros) state1))))
 :hints (("Goal" :induct (s260-induct-before-step pins prior fixed edge rom s ghost g)
       :in-theory (union-theories '(s260-induct-before-step s260-before-accepted-step-p acl2::tp-pins-p s260-state-after-pins s260-serializer-after-pins
             s260-reference-after-pins endp atom car-cons cdr-cons) (theory 'minimal-theory)))
        ("Subgoal *1/2" :use ((:instance s260-command-at-binary-pin (p (car pins)))
                   (:instance s260-before-fetch-zeros-at-any-command-pin (p (car pins))))
          :expand ((s260-before-accepted-step-p pins edge rom s) (acl2::tp-pins-p pins) (s260-state-after-pins pins prior fixed)
                (s260-reference-after-pins pins edge rom s) (s260-serializer-after-pins pins prior fixed g))
          :in-theory (union-theories '(s260-command-invariant endp atom car-cons cdr-cons) (theory 'minimal-theory)))))
(defund s260-post-reset-state (powerup)
 (b* (((mv next & &) (s260-instrumented-rise (svex-env-extract (svex-alist-keys (car (s260-machine))) powerup) '(0 1) (s260-source-configuration)))) next))
(defthmd s260-first-launch-context-from-reset
 (b* ((fixed (s260-source-configuration)) (prior (s260-post-reset-state powerup))
      (ref (s260-reference-after-pins history 1 rom (acl2::tp-reset))) (state1 (s260-state-after-pins history prior fixed))
      (g (s260-serializer-after-pins history prior fixed nil)))
   (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset)))
    (and (s260-command-invariant state1 fixed ref g) (s260-binding-agrees-p (s260-before-fetch-zeros) state1)
         (s260-known-tape-word-p 0 state1 ref))))
 :hints (("Goal" :use ((:instance s260-launch-context-after-command-prefix (fixed (s260-source-configuration)) (pins history) (edge 1) (s (acl2::tp-reset))
           (prior (s260-post-reset-state powerup)) (g nil))
        (:instance s260-state-after-commands-preserves-tape (probe 0) (fixed (s260-source-configuration)) (pins history) (edge 1) (s (acl2::tp-reset))
           (prior (s260-post-reset-state powerup)) (g nil))
        (:instance s260-reset-command-invariant (rx 1) (fixed (s260-source-configuration)) (prior (svex-env-extract (svex-alist-keys (car (s260-machine))) powerup)))
        (:instance s260-first-cursor-after-reset (rx 1) (fixed (s260-source-configuration)) (prior (svex-env-extract (svex-alist-keys (car (s260-machine))) powerup))))
       :in-theory (union-theories '(s260-post-reset-state s260-every-reset-clears-logical-tape (:e bitp) (:e 4vec-p) (:e unsigned-byte-p))
                        (theory 'minimal-theory)))))
(defthm stories260k-rtl-first-accepted-step-fetches-the-first-token-from-the-physical-tape
 (b* ((fixed (s260-source-configuration))
      (ref (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
      (prior (s260-state-after-pins history (s260-post-reset-state powerup) fixed))
      ((mv launched & &) (s260-instrumented-rise prior (list 1 launch-rx) fixed))
      ((mv & pre post) (s260-instrumented-rise launched (list 1 fetch-rx) fixed)))
   (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset))
           (eql (nth 1 (s260-nonrunning-actions ref)) 1) (bitp launch-rx) (bitp fetch-rx))
      (and (equal (s260-pin '("tape_ram" . "CEB") pre) 1)
           (equal (s260-pin '("core" . "tape_addr") pre) 0)
           (equal (s260-pin '("core" . "tape_data") post) (car (acl2::tp-get :tape ref))))))
 :hints (("Goal" :use (s260-first-launch-context-from-reset
       (:instance s260-accepted-step-reads-first-appended-token (s (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
              (g (s260-serializer-after-pins history (s260-post-reset-state powerup) (s260-source-configuration) nil))
              (prior (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)))))
      :in-theory (theory 'minimal-theory))) :rule-classes nil)
