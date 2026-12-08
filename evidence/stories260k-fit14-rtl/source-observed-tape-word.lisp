(in-package "SV")

(include-book "source-v2-step-launch" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))

(defconst *s260-tape-contact-outputs* '(("tape_ram" . "ADB") ("tape_ram" . "ADA") ("tape_ram" . "DI") ("core" . "tape_data")))
(defconst *s260-tape-contact-inputs* '(("core" . "tape_addr") "length" "tape_write_data" ("tape_ram" . "DO")))
(defconst *s260-tape-contact-locals* '("addr" "n" "d" "q"))
(defconst *s260-tape-contact-wires* '((concat 3 0 (concat 7 "addr" 0)) (concat 3 0 (concat 8 "n" 0)) (concat 9 "d" 0) (concat 9 "q" 0)))
(defthmd s260-tape-contact-wiring-certified
 (s260-projected-circuit-okp *s260-tape-contact-outputs* *s260-tape-contact-inputs* *s260-tape-contact-locals* *s260-tape-contact-wires* (s260-instrumented-ports) nil)
 :hints (("Goal" :in-theory (union-theories '((:e s260-projected-circuit-okp) (:e s260-instrumented-ports)) (theory 'minimal-theory)))))
(defthmd s260-tape-contact-expression-values
 (equal (svexlist-eval *s260-tape-contact-wires* (pairlis$ *s260-tape-contact-locals* (s260-port-values *s260-tape-contact-inputs* snap)))
      (list (4vec-concat 3 0 (4vec-concat 7 (s260-core-pin "tape_addr" snap) 0))
            (4vec-concat 3 0 (4vec-concat 8 (s260-pin "length" snap) 0))
            (4vec-concat 9 (s260-pin "tape_write_data" snap) 0)
            (4vec-concat 9 (s260-pin '("tape_ram" . "DO") snap) 0)))
 :hints (("Goal" :in-theory (enable svexlist-eval svex-eval svex-apply s260-core-pin s260-pin s260-port-values svex-env-lookup pairlis$))))
(defthmd s260-four-tape-contacts
 (equal (s260-port-values *s260-tape-contact-outputs* snap) (list (s260-pin '("tape_ram" . "ADB") snap) (s260-pin '("tape_ram" . "ADA") snap)
         (s260-pin '("tape_ram" . "DI") snap) (s260-core-pin "tape_data" snap)))
 :hints (("Goal" :in-theory (enable s260-port-values s260-pin s260-core-pin))))
(defthmd s260-concrete-tape-contact-equations
 (let ((snap (svex-alist-eval (s260-instrumented-ports) env)))
   (and (equal (s260-pin '("tape_ram" . "ADB") snap) (4vec-concat 3 0 (4vec-concat 7 (s260-core-pin "tape_addr" snap) 0)))
        (equal (s260-pin '("tape_ram" . "ADA") snap) (4vec-concat 3 0 (4vec-concat 8 (s260-pin "length" snap) 0)))
        (equal (s260-pin '("tape_ram" . "DI") snap) (4vec-concat 9 (s260-pin "tape_write_data" snap) 0))
        (equal (s260-core-pin "tape_data" snap) (4vec-concat 9 (s260-pin '("tape_ram" . "DO") snap) 0))))
 :hints (("Goal" :use (s260-tape-contact-wiring-certified
          (:instance s260-projected-circuit-denotes (outputs *s260-tape-contact-outputs*) (inputs *s260-tape-contact-inputs*) (locals *s260-tape-contact-locals*)
                (exprs *s260-tape-contact-wires*) (table (s260-instrumented-ports)) (pins nil)))
    :in-theory (union-theories '(s260-tape-contact-expression-values s260-four-tape-contacts (:e s260-binding-agrees-p) s260-binding-agrees-p cons-equal car-cons cdr-cons)
                  (theory 'minimal-theory)))))
(defthmd s260-packed-tape-address
 (implies (and (natp w) (unsigned-byte-p w addr))
   (let ((ad (4vec-concat 3 0 (4vec-concat w addr 0)))) (and (natp ad) (equal (logtail 3 ad) addr))))
 :hints (("Goal" :in-theory (enable 4vec-concat 4vec->upper 4vec->lower 4vec 2vec-p 2vec->val 2vec))))
(defthmd s260-observer-reads-nine-lanes
 (implies (integerp (4vec-concat 9 raw 0)) (equal (s260-pin-word raw 9 nil) (4vec-concat 9 raw 0)))
 :hints (("Goal" :in-theory (enable s260-pin-word 4vec-zero-ext 4vec-part-select 4vec-concat 4vec-rsh 4vec->upper 4vec->lower 4vec 2vec-p 2vec->val 2vec))))
(defthmd s260-bus-index-is-natural (implies (unsigned-byte-p w addr) (natp addr)))
(defthmd s260-observer-tape-read-at-samples
 (let* ((pre (svex-alist-eval (s260-instrumented-ports) lo)) (post (svex-alist-eval (s260-instrumented-ports) hi))
        (pos (s260-core-pin "tape_addr" pre)) (data (s260-core-pin "tape_data" post)))
  (implies (and (eql (s260-pin '("tape_ram" . "CEB") pre) 1) (unsigned-byte-p 7 pos) (integerp data))
     (equal (s260-tape-row nil pre post) (list (list :tape (list :tape pos) data)))))
 :hints (("Goal" :use ((:instance s260-bus-index-is-natural (w 7) (addr (s260-core-pin "tape_addr" (svex-alist-eval (s260-instrumented-ports) lo)))) (:instance s260-concrete-tape-contact-equations (env lo)) (:instance s260-concrete-tape-contact-equations (env hi))
             (:instance s260-packed-tape-address (w 7) (addr (s260-core-pin "tape_addr" (svex-alist-eval (s260-instrumented-ports) lo)))))
     :in-theory (union-theories '(s260-tape-row s260-observed-lane s260-address-from-pins s260-observer-reads-nine-lanes (:e equal) (:e member-equal)
             (:e eq) (:e eql) (:e natp) (:e cons)) (theory 'minimal-theory)))))

(defthmd s260-tape-read-record-on-a-rise
 (b* (((mv & pre post) (s260-instrumented-rise prior pins fixed)) (pos (s260-core-pin "tape_addr" pre)) (data (s260-core-pin "tape_data" post)))
  (implies (and (equal (s260-pin '("tape_ram" . "CEB") pre) 1) (unsigned-byte-p 7 pos) (integerp data))
     (equal (s260-tape-row nil pre post) (list (list :tape (list :tape pos) data)))))
 :hints (("Goal" :use ((:instance s260-observer-tape-read-at-samples (lo (s260-driving-env prior 0 (car pins) (cadr pins) fixed))
                        (hi (s260-driving-env (svex-alist-eval (car (s260-machine)) (s260-driving-env prior 0 (car pins) (cadr pins) fixed)) 1 (car pins) (cadr pins) fixed))))
     :in-theory (union-theories '(s260-instrumented-rise mv-nth (:e zp) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthm stories260k-rtl-observed-tape-read-is-the-addressed-pre-edge-ram-word
 (b* ((fixed (s260-source-configuration)) ((mv & pre post) (s260-instrumented-rise prior pins fixed))
      (pos (s260-core-pin "tape_addr" pre)) (word (s260-physical-tape-word pos (s260-pin '("tape_ram" . "ram_MEM") pre))))
  (implies (and (4vec-p (car pins)) (4vec-p (cadr pins)) (equal (s260-pin '("tape_ram" . "CEB") pre) 1)
                (unsigned-byte-p 7 pos) (integerp word))
      (equal (s260-tape-row nil pre post) (list (list :tape (list :tape pos) word)))))
 :hints (("Goal" :use ((:instance s260-tape-read-record-on-a-rise (fixed (s260-source-configuration)))
                  stories260k-rtl-tape-preserves-every-other-word-and-returns-old-data-on-a-read)
      :in-theory (union-theories '(s260-core-pin (:e bitp) (:e equal)) (theory 'minimal-theory)))) :rule-classes nil)
(defthmd s260-command-token-upper-bound
 (implies (equal (car (s260-nonrunning-actions s)) 1) (unsigned-byte-p 9 (acl2::tp-token (s260-nonrunning-frame s))))
 :hints (("Goal" :in-theory (e/d (s260-nonrunning-actions s260-reference-actions acl2::tp-token unsigned-byte-p integer-range-p)
                    (s260-nonrunning-frame s260-packet-kind-p acl2::tp-get)))))
(defthmd s260-token-list-append
 (implies (and (acl2::unsigned-byte-listp 9 tape) (unsigned-byte-p 9 tok)) (acl2::unsigned-byte-listp 9 (append tape (list tok))))
 :hints (("Goal" :induct (len tape) :in-theory (enable acl2::unsigned-byte-listp))))
(defthmd s260-typed-tape-after-parsed-command
 (implies (acl2::unsigned-byte-listp 9 (acl2::tp-get :tape s))
          (acl2::unsigned-byte-listp 9 (s260-tape-after-command s)))
 :hints (("Goal" :use (s260-command-token-upper-bound) :in-theory (union-theories '(s260-tape-after-command s260-token-list-append (:e acl2::unsigned-byte-listp)) (theory 'minimal-theory)))))
(defthmd s260-preserve-token-width-at-command-pin
 (b* (((mv next & &) (acl2::tp-cycle p edge rom s)))
 (implies (and (true-listp p) (equal (len p) 2) (bitp (car p)) (bitp (cadr p))
           (s260-command-invariant prior fixed s g) (acl2::unsigned-byte-listp 9 (acl2::tp-get :tape s))
           (or (not (eql (car p) 1)) (eql (nth 1 (s260-nonrunning-actions s)) 0)))
      (acl2::unsigned-byte-listp 9 (acl2::tp-get :tape next))))
 :hints (("Goal" :cases ((equal (car p) 1)) :use (s260-binary-pin-is-a-pair s260-typed-tape-after-parsed-command
       (:instance s260-reference-command-tape-update (rx (cadr p))) (:instance s260-sampled-command-from-invariant (rx (cadr p)))
       (:instance s260-reset-reference-cycle (rx (cadr p)) (state0 s)))
     :in-theory (union-theories '(s260-command-invariant mv-nth (:e zp) (:e acl2::tp-reset) (:e acl2::tp-get) (:e acl2::unsigned-byte-listp) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-reference-tape-width-under-command-prefix
 (implies (and (acl2::tp-pins-p pins) (s260-before-accepted-step-p pins edge rom s)
           (s260-command-invariant prior fixed s g) (acl2::unsigned-byte-listp 9 (acl2::tp-get :tape s)))
     (acl2::unsigned-byte-listp 9 (acl2::tp-get :tape (s260-reference-after-pins pins edge rom s))))
 :hints (("Goal" :induct (s260-induct-before-step pins prior fixed edge rom s ghost g)
        :in-theory (union-theories '(s260-induct-before-step s260-before-accepted-step-p acl2::tp-pins-p s260-reference-after-pins endp atom car-cons cdr-cons) (theory 'minimal-theory)))
        ("Subgoal *1/2" :use ((:instance s260-command-at-binary-pin (p (car pins))) (:instance s260-preserve-token-width-at-command-pin (p (car pins))))
          :expand ((s260-before-accepted-step-p pins edge rom s) (acl2::tp-pins-p pins) (s260-reference-after-pins pins edge rom s))
          :in-theory (union-theories '(endp atom car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-first-tape-token-is-an-integer
 (implies (and (acl2::unsigned-byte-listp 9 tape) (< 0 (len tape))) (integerp (car tape)))
 :hints (("Goal" :expand ((acl2::unsigned-byte-listp 9 tape) (len tape)) :in-theory (enable unsigned-byte-p integer-range-p))))
(defthm stories260k-rtl-first-compute-read-records-the-first-reference-token-at-slot-zero
 (b* ((fixed (s260-source-configuration)) (ref (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
      (prior (s260-state-after-pins history (s260-post-reset-state powerup) fixed))
      ((mv launched & &) (s260-instrumented-rise prior (list 1 launch-rx) fixed)) ((mv & pre post) (s260-instrumented-rise launched (list 1 fetch-rx) fixed)))
   (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset))
           (eql (nth 1 (s260-nonrunning-actions ref)) 1) (bitp launch-rx) (bitp fetch-rx))
      (equal (s260-tape-row nil pre post) (list (list :tape '(:tape 0) (car (acl2::tp-get :tape ref)))))))
 :hints (("Goal" :do-not '(preprocess) :use (
        stories260k-rtl-first-accepted-step-fetches-the-first-token-from-the-physical-tape
        s260-reset-establishes-command-invariant
        (:instance s260-nonrunning-facts-at-launch (s (s260-reference-after-pins history 1 rom (acl2::tp-reset))))
        (:instance s260-reference-tape-width-under-command-prefix (pins history) (prior (s260-post-reset-state powerup)) (fixed (s260-source-configuration)) (edge 1) (s (acl2::tp-reset)) (g nil))
        (:instance s260-first-tape-token-is-an-integer (tape (acl2::tp-get :tape (s260-reference-after-pins history 1 rom (acl2::tp-reset)))))
        (:instance s260-tape-read-record-on-a-rise (prior (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 launch-rx) (s260-source-configuration)))) (pins (list 1 fetch-rx)) (fixed (s260-source-configuration))))
     :in-theory (union-theories '(s260-core-pin (:e unsigned-byte-p) (:e acl2::tp-reset) (:e acl2::tp-get) (:e acl2::unsigned-byte-listp)) (theory 'minimal-theory)))) :rule-classes nil)
