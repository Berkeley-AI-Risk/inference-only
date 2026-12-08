(in-package "SV")

(include-book "source-running-tape-contents" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-reached-fast-instructions" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

; PC zero reads the tape at the running position. The physical read
; persists through the wait clock and supplies its value to COPY at issue.

(defthmd s260-tape-address-projection-checked
  (s260-projected-circuit-okp '(("core" . "tape_addr")) '(("core" . "pos"))
                            '("pos") '("pos") (s260-instrumented-ports) '(("clk" . 0)))
  :hints (("Goal" :in-theory (union-theories '((:e s260-projected-circuit-okp) (:e s260-instrumented-ports))
                                     (theory 'minimal-theory)))))

(defthmd s260-tape-position-in-the-address-contacts
  (equal (nth 5 (s260-port-values (s260-address-input-paths) pre)) (s260-core-pin "pos" pre))
  :hints (("Goal" :in-theory (enable s260-port-values s260-core-pin s260-pin nth (:e s260-address-input-paths)))))

(defthmd s260-the-sampled-tape-address-aliases-position
  (b* (((mv & pre &) (s260-instrumented-rise prior pins fixed)))
    (equal (s260-core-pin "tape_addr" pre) (s260-core-pin "pos" pre)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-tape-address-projection-checked
                 (:instance s260-instrumented-combinational-ports
                   (outputs '(("core" . "tape_addr"))) (inputs '(("core" . "pos")))
                   (locals '("pos")) (exprs '("pos"))))
           :in-theory (enable s260-core-pin s260-pin s260-port-values svexlist-eval
                              s260-string-wire-denotes svex-env-lookup pairlis$))))

(defthmd s260-running-tape-address-is-the-source-position
  (b* (((mv & pre &) (s260-instrumented-rise prior (list 1 rx) fixed)))
    (equal (s260-core-pin "tape_addr" pre) (nth 8 (s260-saved-cursor prior fixed))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-the-sampled-tape-address-aliases-position (pins (list 1 rx)))
                 (:instance s260-tape-position-in-the-address-contacts
                   (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))
                 s260-address-inputs-from-the-saved-running-cursor)
           :in-theory (union-theories '(nth (:e zp) (:e binary-+) (:e car) (:e cdr) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-a-live-token-position-is-within-the-tape
  (implies (and (s14-progress-domain q) (equal n (+ 1 (nth 9 q))))
           (and (unsigned-byte-p 7 (nth 8 q)) (unsigned-byte-p 11 (nth 8 q)) (< (nth 8 q) n)))
  :hints (("Goal" :in-theory (union-theories '(s14-progress-domain s260-progress-vector-fields
                                             unsigned-byte-p integer-range-p natp (:e expt))
                                           (theory 'minimal-theory)))))

(defthmd s260-copy-control-follows-the-matched-cursor-before-clear
  (b* ((pins (list 1 rx))
       ((mv & pre &) (s260-instrumented-rise prior pins fixed))
       ((mv & service &) (s260-service-rise prior pins fixed))
       (q (s260-saved-cursor prior fixed)))
    (implies (and (bitp rx) (s260-core-matches-running-model prior fixed s rom)
                  (equal (s260-pin "clear" service) 0))
             (equal (s260-port-values *s260-copy-control-ports* pre)
                    (list 1 0 (nth 2 q) (acl2::tp-get :age s) 0))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-copy-control-is-the-cursor-prefix
                   (snap (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))
                 (:instance s260-busy-alias-on-the-low-phase (pins (list 1 rx)))
                 (:instance s260-carry-source-cursor (pins (list 1 rx)))
                 (:instance s260-original-groups-on-both-edges (paths (s260-cursor-outputs t)) (pins (list 1 rx)))
                 (:instance s260-same-command-contact (path "clear") (pins (list 1 rx)))
                 (:instance s260-source-legal-registers-identify-live-coordinates (q (s260-saved-cursor prior fixed)))
                 stories260k-rtl-all-104-source-sites-select-the-current-model-transaction-and-drive-its-opcode)
           :in-theory (union-theories '(s260-core-matches-running-model
                                       (:e s260-cursor-outputs) (:e s260-projected-paths-known-p)
                                       (:e s260-original-name-p) (:e s260-machine) (:e bitp) (:e equal)
                                       nth (:e zp) (:e binary-+) (:e car) (:e cdr) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-copy-control-follows-the-matched-running-cursor
  (b* ((pins (list 1 rx))
       ((mv & pre &) (s260-instrumented-rise prior pins fixed))
       ((mv & service &) (s260-service-rise prior pins fixed))
       (q (s260-saved-cursor prior fixed)))
    (implies (and (bitp rx) (s260-core-matches-running-model prior fixed s rom)
                  (s260-compute-edge-permitted-p service))
             (equal (s260-port-values *s260-copy-control-ports* pre)
                    (list 1 0 (nth 2 q) (acl2::tp-get :age s) 0))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-copy-control-follows-the-matched-cursor-before-clear
                 (:instance s260-running-reset-and-cancel-contacts (pins (list 1 rx))))
           :in-theory (union-theories '(s260-compute-edge-permitted-p (:e bitp) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-a-permitted-copy-fetch-enables-the-tape
  (b* ((pins (list 1 rx))
       ((mv & pre &) (s260-instrumented-rise prior pins fixed))
       ((mv & service &) (s260-service-rise prior pins fixed)))
    (implies (and (bitp rx) (s260-core-matches-running-model prior fixed s rom)
                  (s260-compute-edge-permitted-p service)
                  (equal (nth 2 (s260-saved-cursor prior fixed)) 0)
                  (equal (acl2::tp-get :age s) 0))
             (equal (s260-pin '("tape_ram" . "CEB") pre) 1)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-copy-control-follows-the-matched-running-cursor
                 (:instance stories260k-rtl-copy-slot-routes-the-tape-word-to-issue-result-and-token-writeback (age 0))
                 (:instance s260-copy-pin-lists
                   (snap (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))))
           :in-theory (union-theories '(s260-copy-values binary-append cons-equal (:e unsigned-byte-p) (:e eql)
                                       (:e equal) (:e consp) (:e car) (:e cdr) car-cons cdr-cons)
                                     (theory 'minimal-theory)))))

(defthmd s260-a-permitted-running-copy-fetch-loads-the-current-word
  (b* ((fixed (s260-source-configuration))
       ((mv & pre post) (s260-instrumented-rise prior (list 1 rx) fixed))
       ((mv & service &) (s260-service-rise prior (list 1 rx) fixed))
       (q (s260-saved-cursor prior fixed))
       (pos (nth 8 q))
       (tape (acl2::tp-get :tape s)))
    (implies (and (bitp rx) (s260-core-matches-running-model prior fixed s rom)
                  (s260-compute-edge-permitted-p service)
                  (equal (nth 2 q) 0) (equal (acl2::tp-get :age s) 0)
                  (s260-last-position-agrees-with-tape prior fixed s)
                  (s260-known-tape-word-p pos prior s))
             (and (equal (s260-pin '("tape_ram" . "CEB") pre) 1)
                  (equal (s260-core-pin "tape_addr" pre) pos)
                  (equal (s260-core-pin "tape_data" post) (nth pos tape)))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-a-permitted-copy-fetch-enables-the-tape (fixed (s260-source-configuration)))
                 (:instance s260-running-tape-address-is-the-source-position (fixed (s260-source-configuration)))
                 (:instance s260-tape-state-carried-between-rises (pins (list 1 rx)) (fixed (s260-source-configuration)))
                 (:instance s260-a-live-token-position-is-within-the-tape
                   (q (s260-saved-cursor prior (s260-source-configuration))) (n (len (acl2::tp-get :tape s))))
                 (:instance stories260k-rtl-tape-preserves-every-other-word-and-returns-old-data-on-a-read
                   (pins (list 1 rx))))
           :in-theory (union-theories '(s260-core-matches-running-model s260-last-position-agrees-with-tape
                                       s260-known-tape-word-p s260-core-pin s260-bit-pins-are-four-state
                                       nfix natp unsigned-byte-p integer-range-p (:e expt) (:e cons) (:e equal)
                                       (:e bitp) (:e 4vec-p) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-reference-token-copy-at-any-position
  (implies (and (unsigned-byte-p 7 pos) (unsigned-byte-p 9 (nth pos tape)))
           (equal (s260-model-transaction-at-source-site 0 i j k ell pos ram rom tape)
                  (list :copy (list (list (list :tape pos) (nth pos tape))) '(:token) (nth pos tape))))
  :hints (("Goal" :in-theory (e/d (s260-model-transaction-at-source-site s260-reference-index-env
                                  s260-address-instruction acl2::tp-transaction acl2::tp-value acl2::tp-args
                                  acl2::tp-read acl2::tp-address acl2::tp-index acl2::tp-indices)
                                 (nth loghead logext))
           :do-not-induct t)))

(defthmd s260-a-known-nine-bit-token-denotes-the-copy-argument
  (implies (unsigned-byte-p 9 tok)
           (s260-fast-source-operands-match (list :copy (list (list key tok)) '(:token) tok)
                                            tok b c d weight exp))
  :hints (("Goal" :in-theory (e/d (s260-fast-source-operands-match s260-fast-bus-denotes
                            unsigned-byte-p signed-byte-p integer-range-p)
                           (logext loghead))
           :do-not-induct t)))

(defthmd s260-matched-token-copy-wait-holds-the-tape-word
  (b* ((fixed (s260-source-configuration)) (p (list 1 rx))
       ((mv next & &) (s260-instrumented-rise prior p fixed)))
    (implies (and (bitp rx) (s260-core-matches-running-model prior fixed s rom)
                  (s260-compute-edge-permitted-p (mv-nth 1 (s260-service-rise prior p fixed)))
                  (equal (nth 2 (s260-saved-cursor prior fixed)) 0)
                  (equal (acl2::tp-get :age s) 1))
             (equal (car (s260-copy-registers next fixed)) (car (s260-copy-registers prior fixed)))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-copy-control-follows-the-matched-running-cursor (fixed (s260-source-configuration)))
                 (:instance stories260k-rtl-copy-slot-routes-the-tape-word-to-issue-result-and-token-writeback
                   (fixed (s260-source-configuration)) (age 1))
                 (:instance s260-tape-output-holds-without-read)
                 (:instance s260-copy-register-components (fixed (s260-source-configuration)))
                 (:instance s260-copy-pin-lists
                   (snap (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) (s260-source-configuration))))))
           :in-theory (union-theories '(s260-copy-values binary-append cons-equal (:e unsigned-byte-p) (:e eql)
                                       (:e equal) (:e consp) (:e car) (:e cdr) car-cons cdr-cons)
                                     (theory 'minimal-theory)))))

(defthmd s260-matched-token-copy-issue-takes-its-first-argument-from-the-registered-read
  (b* ((fixed (s260-source-configuration)) (p (list 1 rx))
       ((mv & pre &) (s260-instrumented-rise prior p fixed))
       ((mv & service &) (s260-service-rise prior p fixed)))
    (implies (and (bitp rx) (s260-core-matches-running-model prior fixed s rom)
                  (equal (s260-pin "clear" service) 0)
                  (equal (nth 2 (s260-saved-cursor prior fixed)) 0)
                  (equal (acl2::tp-get :age s) 2))
             (equal (s260-core-pin "arg0" pre) (car (s260-copy-registers prior fixed)))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-copy-control-follows-the-matched-cursor-before-clear (fixed (s260-source-configuration)))
                 (:instance stories260k-rtl-copy-slot-routes-the-tape-word-to-issue-result-and-token-writeback
                   (fixed (s260-source-configuration)) (age 2))
                 (:instance s260-copy-register-components (fixed (s260-source-configuration)))
                 (:instance s260-copy-pin-lists
                   (snap (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) (s260-source-configuration))))))
           :in-theory (union-theories '(s260-copy-values binary-append cons-equal (:e unsigned-byte-p) (:e eql)
                                       (:e equal) (:e consp) (:e car) (:e cdr) car-cons cdr-cons)
                                     (theory 'minimal-theory)))))

(defthmd s260-a-permitted-running-copy-fetch-saves-the-current-tape-word
  (b* ((fixed (s260-source-configuration)) (pins (list 1 rx))
       ((mv next & &) (s260-service-rise prior pins fixed))
       ((mv & service &) (s260-service-rise prior pins fixed))
       (q (s260-saved-cursor prior fixed)) (pos (nth 8 q)))
    (implies (and (bitp rx) (s260-core-matches-running-model prior fixed s rom)
                  (s260-compute-edge-permitted-p service)
                  (equal (nth 2 q) 0) (equal (acl2::tp-get :age s) 0)
                  (s260-last-position-agrees-with-tape prior fixed s)
                  (s260-known-tape-word-p pos prior s))
             (equal (car (s260-copy-registers next fixed)) (nth pos (acl2::tp-get :tape s)))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-permitted-running-copy-fetch-loads-the-current-word
                 (:instance s260-copy-register-components (fixed (s260-source-configuration))))
           :in-theory (union-theories '(s260-core-pin s260-same-service-state (:e cons) (:e equal))
                                     (theory 'minimal-theory)))))

(defthmd s260-two-intake-clocks-preserve-the-instruction-site-and-reach-issue
  (b* ((p0 (list 1 fetch-rx)) (p1 (list 1 wait-rx))
       ((mv s1 pre0 &) (s260-service-rise prior p0 fixed))
       ((mv s2 pre1 &) (s260-service-rise s1 p1 fixed))
       ((mv m1 & &) (acl2::tp-cycle p0 edge rom s))
       ((mv m2 & &) (acl2::tp-cycle p1 (1+ edge) rom m1))
       (pc (nth 2 (s260-saved-cursor prior fixed))))
    (implies (and (bitp fetch-rx) (bitp wait-rx)
                  (s260-core-matches-running-model prior fixed s rom) (equal (acl2::tp-get :age s) 0)
                  (equal (s260-pin "clear" pre0) 0) (equal (s260-pin "clear" pre1) 0)
                  (not (s260-reference-cancel-p s)) (not (s260-reference-cancel-p m1)))
             (and (s260-compute-edge-permitted-p pre0) (s260-compute-edge-permitted-p pre1)
                  (s260-core-matches-running-model s1 fixed m1 rom) (s260-core-matches-running-model s2 fixed m2 rom)
                  (equal (nth 2 (s260-saved-cursor s1 fixed)) pc)
                  (equal (nth 2 (s260-saved-cursor s2 fixed)) pc)
                  (equal (acl2::tp-get :age m1) 1) (equal (acl2::tp-get :age m2) 2))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-fetch-and-wait-exclude-faults-at-every-reached-instruction
                 (:instance s260-synchronized-intake-clock (rx fetch-rx))
                 (:instance s260-synchronized-intake-clock (rx wait-rx)
                   (prior (mv-nth 0 (s260-service-rise prior (list 1 fetch-rx) fixed)))
                   (s (mv-nth 0 (acl2::tp-cycle (list 1 fetch-rx) edge rom s))) (edge (1+ edge))))
           :in-theory (union-theories '((:e natp) (:e <) (:e equal) (:e binary-+))
                                      (theory 'minimal-theory)))))

(defthmd s260-the-running-token-copy-feeds-the-current-tape-word-to-issue
  (b* ((fixed (s260-source-configuration))
       (p0 (list 1 fetch-rx)) (p1 (list 1 wait-rx)) (p2 (list 1 issue-rx))
       ((mv s1 pre0 &) (s260-service-rise prior p0 fixed))
       ((mv s2 pre1 &) (s260-service-rise s1 p1 fixed))
       ((mv & issue &) (s260-service-rise s2 p2 fixed))
       ((mv & sampled &) (s260-instrumented-rise s2 p2 fixed))
       ((mv m1 & &) (acl2::tp-cycle p0 edge rom s))
       (q (s260-saved-cursor prior fixed)) (pos (nth 8 q))
       (tape (acl2::tp-get :tape s)))
    (implies (and (bitp fetch-rx) (bitp wait-rx) (bitp issue-rx)
                  (s260-core-matches-running-model prior fixed s rom)
                  (equal (acl2::tp-get :age s) 0) (equal (nth 2 q) 0)
                  (equal (s260-pin "clear" pre0) 0) (equal (s260-pin "clear" pre1) 0)
                  (equal (s260-pin "clear" issue) 0)
                  (not (s260-reference-cancel-p s)) (not (s260-reference-cancel-p m1))
                  (s260-last-position-agrees-with-tape prior fixed s)
                  (s260-known-tape-word-p pos prior s))
             (equal (s260-core-pin "arg0" sampled) (nth pos tape))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-two-intake-clocks-preserve-the-instruction-site-and-reach-issue
                   (fixed (s260-source-configuration)))
                 (:instance s260-a-permitted-running-copy-fetch-saves-the-current-tape-word (rx fetch-rx))
                 (:instance s260-matched-token-copy-wait-holds-the-tape-word
                   (prior (mv-nth 0 (s260-service-rise prior (list 1 fetch-rx) (s260-source-configuration))))
                   (s (mv-nth 0 (acl2::tp-cycle (list 1 fetch-rx) edge rom s))) (rx wait-rx))
                 (:instance s260-matched-token-copy-issue-takes-its-first-argument-from-the-registered-read
                   (prior (mv-nth 0 (s260-service-rise
                            (mv-nth 0 (s260-service-rise prior (list 1 fetch-rx) (s260-source-configuration)))
                            (list 1 wait-rx) (s260-source-configuration)))) (rx issue-rx)
                   (s (mv-nth 0 (acl2::tp-cycle (list 1 wait-rx) (1+ edge) rom
                                    (mv-nth 0 (acl2::tp-cycle (list 1 fetch-rx) edge rom s)))))))
           :in-theory (union-theories '(s260-core-pin s260-same-service-state (:e cons)
                                       (:e natp) (:e <) (:e equal) (:e binary-+))
                                     (theory 'minimal-theory)))))

(defthmd s260-a-matched-token-copy-uses-the-current-reference-tape-position
  (b* ((q (s260-saved-cursor prior fixed)) (pos (nth 8 q)) (tape (acl2::tp-get :tape s))
       (word (nth pos tape)))
    (implies (and (s260-core-matches-running-model prior fixed s rom)
                  (s260-last-position-agrees-with-tape prior fixed s)
                  (equal (nth 2 q) 0) (acl2::unsigned-byte-listp 9 tape))
             (and (unsigned-byte-p 9 word)
                  (equal (acl2::m5d-inflight rom s)
                         (list :copy (list (list (list :tape pos) word)) '(:token) word)))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance stories260k-rtl-all-104-source-sites-select-the-current-model-transaction-and-drive-its-opcode (rx 0))
                 (:instance s260-a-live-token-position-is-within-the-tape
                   (q (s260-saved-cursor prior fixed)) (n (len (acl2::tp-get :tape s))))
                 (:instance s260-tape-positions-hold-nine-bit-tokens
                   (pos (nth 8 (s260-saved-cursor prior fixed))) (tape (acl2::tp-get :tape s)))
                 (:instance s260-reference-token-copy-at-any-position
                   (i (nth 4 (s260-saved-cursor prior fixed))) (j (nth 5 (s260-saved-cursor prior fixed)))
                   (k (nth 6 (s260-saved-cursor prior fixed))) (ell (nth 7 (s260-saved-cursor prior fixed)))
                   (pos (nth 8 (s260-saved-cursor prior fixed))) (ram (acl2::tp-get :ram s)) (tape (acl2::tp-get :tape s))))
           :in-theory (union-theories '(s260-core-matches-running-model s260-last-position-agrees-with-tape
                                       s260-site-transaction-for-cursor unsigned-byte-p integer-range-p natp
                                       (:e expt) (:e bitp) (:e equal))
                                      (theory 'minimal-theory)))))

(defthmd s260-the-token-copy-site-of-the-first-step-has-its-tape-operand
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration)) (ref (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
       (before (s260-state-after-pins history (s260-post-reset-state powerup) fixed)) (owner (1+ (len history)))
       ((mv launched & &) (s260-instrumented-rise before (list 1 rx) fixed))
       ((mv running & &) (acl2::tp-cycle (list 1 rx) owner rom ref))
       (ending (s260-state-after-pins segment launched fixed))
       (model (s260-reference-after-pins segment (1+ owner) rom running))
       (q (s260-saved-cursor ending fixed)) (pos (nth 8 q)) (tape (acl2::tp-get :tape model)))
    (implies
      (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset))
           (equal (nth 1 (s260-nonrunning-actions ref)) 1) (bitp rx)
           (acl2::tp-pins-p segment) (s260-compute-segment-p segment launched fixed)
           (s260-model-without-cancel segment (1+ owner) rom running)
           (consp (acl2::tp-get :plan model))
           (equal (nth 2 q) 0))
      (and (s260-core-matches-running-model ending fixed model rom)
           (s260-last-position-agrees-with-tape ending fixed model)
           (s260-known-tape-word-p pos ending model)
           (unsigned-byte-p 9 (nth pos tape))
           (equal (acl2::m5d-inflight rom model)
                  (list :copy (list (list (list :tape pos) (nth pos tape))) '(:token) (nth pos tape))))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-first-step-establishes-actual-model-agreement (rom (s260-trained-tensors)))
                 (:instance s260-last-position-agrees-at-first-launch (rom (s260-trained-tensors)))
                 (:instance s260-tape-extent-through-any-running-prefix
                   (pins segment) (prior (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration)))) (fixed (s260-source-configuration))
                   (edge (1+ (1+ (len history)))) (rom (s260-trained-tensors)) (s (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset))))))
                 s260-the-reference-tape-through-first-step-contains-nine-bit-tokens
                 (:instance s260-a-matched-token-copy-uses-the-current-reference-tape-position
                   (prior (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration))) (fixed (s260-source-configuration)) (rom (s260-trained-tensors)) (s (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))))
                 (:instance s260-a-live-token-position-is-within-the-tape
                   (q (s260-saved-cursor (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration)) (s260-source-configuration))) (n (len (acl2::tp-get :tape (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))))))
                 (:instance stories260k-rtl-every-occupied-tape-word-matches-the-model-through-the-nonterminal-first-step
                   (probe (nth 8 (s260-saved-cursor (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration)) (s260-source-configuration))))))
           :in-theory (union-theories '(s260-core-matches-running-model s260-last-position-agrees-with-tape
                                       s260-known-tape-word-p nfix natp unsigned-byte-p integer-range-p
                                       (:e equal) (:e expt) (:e binary-+) acl2::fold-consts-in-+)
                                      (theory 'minimal-theory)))))

(defthmd s260-reached-token-copy-supplies-the-fast-issue-sample
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration)) (ref (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
       (before (s260-state-after-pins history (s260-post-reset-state powerup) fixed)) (owner (1+ (len history)))
       ((mv launched & &) (s260-instrumented-rise before (list 1 rx) fixed))
       ((mv running & &) (acl2::tp-cycle (list 1 rx) owner rom ref))
       (ending (s260-state-after-pins segment launched fixed))
       (model (s260-reference-after-pins segment (1+ owner) rom running))
       (pc (nth 2 (s260-saved-cursor ending fixed)))
       (tx (acl2::m5d-inflight rom model)) (edge (+ (len segment) (1+ owner)))
       (slot (list* (list 1 fetch-rx) (list 1 wait-rx) (list 1 issue-rx) tail)))
    (implies
      (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset))
           (equal (nth 1 (s260-nonrunning-actions ref)) 1) (bitp rx)
           (acl2::tp-pins-p segment) (s260-compute-segment-p segment launched fixed)
           (s260-model-without-cancel segment (1+ owner) rom running) (consp (acl2::tp-get :plan model))
           (equal (acl2::tp-get :age model) 0) (equal pc 0)
           (acl2::tp-pins-p slot) (s260-released-before-clear-p slot ending fixed)
           (s260-model-without-cancel slot edge rom model))
      (s260-fast-third-clock-p slot ending fixed tx)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-the-token-copy-site-of-the-first-step-has-its-tape-operand
                 (:instance s260-uninterrupted-first-three-clocks-supply-the-input-domain-for-intake
                   (prior (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration))) (fixed (s260-source-configuration)) (rom (s260-trained-tensors)) (s (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))) (edge (+ (len segment) (1+ (1+ (len history))))))
                 (:instance s260-three-released-pins-observed-at-start-of-a-slot
                   (prior (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration))) (fixed (s260-source-configuration)))
                 (:instance s260-the-running-token-copy-feeds-the-current-tape-word-to-issue
                   (prior (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration))) (rom (s260-trained-tensors)) (s (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))) (edge (+ (len segment) (1+ (1+ (len history))))))
                 (:instance s260-a-known-nine-bit-token-denotes-the-copy-argument
                   (tok (nth (nth 8 (s260-saved-cursor (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration)) (s260-source-configuration))) (acl2::tp-get :tape (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset))))))))
                   (key (list :tape (nth 8 (s260-saved-cursor (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration)) (s260-source-configuration)))))
                   (b (s260-core-pin "arg1" (mv-nth 1 (s260-instrumented-rise (mv-nth 0 (s260-service-rise (mv-nth 0 (s260-service-rise (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration)) (list 1 fetch-rx) (s260-source-configuration))) (list 1 wait-rx) (s260-source-configuration))) (list 1 issue-rx) (s260-source-configuration)))))
                   (c (s260-core-pin "arg2" (mv-nth 1 (s260-instrumented-rise (mv-nth 0 (s260-service-rise (mv-nth 0 (s260-service-rise (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration)) (list 1 fetch-rx) (s260-source-configuration))) (list 1 wait-rx) (s260-source-configuration))) (list 1 issue-rx) (s260-source-configuration)))))
                   (d (s260-core-pin "arg3" (mv-nth 1 (s260-instrumented-rise (mv-nth 0 (s260-service-rise (mv-nth 0 (s260-service-rise (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration)) (list 1 fetch-rx) (s260-source-configuration))) (list 1 wait-rx) (s260-source-configuration))) (list 1 issue-rx) (s260-source-configuration)))))
                   (weight (s260-core-pin "weight_q" (mv-nth 1 (s260-instrumented-rise (mv-nth 0 (s260-service-rise (mv-nth 0 (s260-service-rise (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration)) (list 1 fetch-rx) (s260-source-configuration))) (list 1 wait-rx) (s260-source-configuration))) (list 1 issue-rx) (s260-source-configuration)))))
                   (exp (s260-core-pin "exp_value" (mv-nth 1 (s260-instrumented-rise (mv-nth 0 (s260-service-rise (mv-nth 0 (s260-service-rise (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration)) (list 1 fetch-rx) (s260-source-configuration))) (list 1 wait-rx) (s260-source-configuration))) (list 1 issue-rx) (s260-source-configuration)))))))
           :in-theory (union-theories '(s260-fast-third-clock-p s260-short-issue-status-p
                                       atom eq (:e equal) (:e consp) (:e car) (:e cdr) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-each-prefix-of-a-reached-token-copy-has-correct-issue-inputs
 (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration)) (ref (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
     (prior (s260-state-after-pins history (s260-post-reset-state powerup) fixed)) (owner (1+ (len history)))
     ((mv launched & &) (s260-instrumented-rise prior (list 1 rx) fixed)) ((mv running & &) (acl2::tp-cycle (list 1 rx) owner rom ref))
     (ending (s260-state-after-pins segment launched fixed)) (model (s260-reference-after-pins segment (1+ owner) rom running))

     (edge (+ (len segment) (1+ owner))) (tx (acl2::m5d-inflight rom model)) (pc (nth 2 (s260-saved-cursor ending fixed))))
   (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset)) (equal (nth 1 (s260-nonrunning-actions ref)) 1) (bitp rx)
       (acl2::tp-pins-p segment) (s260-compute-segment-p segment launched fixed) (s260-model-without-cancel segment (1+ owner) rom running)
       (consp (acl2::tp-get :plan model))
      (equal (acl2::tp-get :age model) 0)
     (acl2::tp-pins-p slot) (s260-released-before-clear-p slot ending fixed) (s260-model-without-cancel slot edge rom model) (equal pc 0)) (s260-fast-third-clock-p slot ending fixed tx)))
 :hints (("Goal" :do-not '(preprocess) :cases ((consp (cddr slot)))
    :use ((:instance s260-a-short-prefix-does-not-sample-fast-inputs (prior (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration))) (fixed (s260-source-configuration)) (tx (acl2::m5d-inflight (s260-trained-tensors) (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset))))))))
      (:instance s260-first-three-released-pairs-reconstruct-the-slot (prior (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration))) (fixed (s260-source-configuration)))
      (:instance s260-reached-token-copy-supplies-the-fast-issue-sample (fetch-rx (cadar slot)) (wait-rx (cadadr slot))
                (issue-rx (cadr (caddr slot))) (tail (cdddr slot))))
    :in-theory (union-theories '(atom s260-third-pair-implies-first-two-pairs) (theory 'minimal-theory)))))

(defthm stories260k-rtl-a-reached-token-copy-retires-correctly-at-every-first-step-position
 (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration)) (ref (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
     (prior (s260-state-after-pins history (s260-post-reset-state powerup) fixed)) (owner (1+ (len history)))
     ((mv launched & &) (s260-instrumented-rise prior (list 1 rx) fixed)) ((mv running & &) (acl2::tp-cycle (list 1 rx) owner rom ref))
     (ending (s260-state-after-pins segment launched fixed)) (model (s260-reference-after-pins segment (1+ owner) rom running))

     (edge (+ (len segment) (1+ owner))) (tx (acl2::m5d-inflight rom model)) (pc (nth 2 (s260-saved-cursor ending fixed))))
   (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset)) (equal (nth 1 (s260-nonrunning-actions ref)) 1) (bitp rx)
       (acl2::tp-pins-p segment) (s260-compute-segment-p segment launched fixed) (s260-model-without-cancel segment (1+ owner) rom running)
       (consp (acl2::tp-get :plan model))
      (equal (acl2::tp-get :age model) 0)
     (acl2::tp-pins-p slot) (s260-released-before-clear-p slot ending fixed) (s260-model-without-cancel slot edge rom model) (<= (len slot) 8) (equal pc 0)) (and (s260-compute-segment-p slot ending fixed) (s260-retired-results-agree slot ending fixed edge rom model)
         (s260-slot-control-position (len slot) tx (s260-state-after-pins slot ending fixed) fixed rom (s260-reference-after-pins slot edge rom model))
         (implies (<= 3 (len slot)) (equal (s260-saved-simple-result (s260-state-after-pins slot ending fixed) fixed) (loghead 64 (nth 3 tx)))))))
 :hints (("Goal" :do-not '(preprocess) :use
  (s260-each-prefix-of-a-reached-token-copy-has-correct-issue-inputs
   s260-the-token-copy-site-of-the-first-step-has-its-tape-operand
   (:instance s260-first-step-keeps-the-controller-aligned-through-each-permitted-running-prefix (rom (s260-trained-tensors)))
   (:instance stories260k-rtl-a-fast-instruction-needs-only-the-selected-operands-and-lookup-status-on-clock-three-to-retire-the-reference-result
     (pins slot) (prior (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration))) (s (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))) (fixed (s260-source-configuration)) (rom (s260-trained-tensors)) (edge (+ (len segment) (1+ (1+ (len history)))))))
   :in-theory (union-theories '((:e s260-fast-op-p) (:e cons) (:e car) (:e equal) car-cons) (theory 'minimal-theory)))) :rule-classes nil)
