(in-package "SV")

(include-book "source-running-retirement-records" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))

; At the two cache copy sites the reached reference value is signed 16-bit.

(defthmd s260-cache-copy-template-produces-its-only-operand
  (b* ((tx (s260-model-transaction-at-source-site pc i j k ell pos ram rom tape)))
    (implies (member-equal pc '(38 39))
             (equal (nth 3 tx) (cadr (car (cadr tx))))))
  :hints (("Goal" :cases ((equal pc 38))
           :in-theory (e/d (s260-model-transaction-at-source-site acl2::tp-transaction acl2::tp-value)
                           (acl2::tp-address acl2::tp-args s260-reference-index-env s260-address-instruction))
           :do-not-induct t)))

(defthmd s260-held-cache-transaction-result-fits-the-cache-word
  (b* ((pc (nth 2 q)) (age (nth 3 q))
       (i (nth 4 q)) (j (nth 5 q)) (k (nth 6 q))
       (ell (nth 7 q)) (pos (nth 8 q)) (limit (nth 9 q))
       (tx (s260-trained-coordinate-transaction q tape)))
    (implies (and (acl2::m5d-live-coordinate-p pc age i j k ell pos limit)
                  (member-equal pc '(38 39)))
             (signed-byte-p 16 (nth 3 tx))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-cache-copy-template-produces-its-only-operand
                   (pc (nth 2 q)) (i (nth 4 q)) (j (nth 5 q)) (k (nth 6 q))
                   (ell (nth 7 q)) (pos (nth 8 q))
                   (ram (s260-trained-prefix-ram (nth 2 q) (nth 4 q) (nth 5 q)
                                                 (nth 6 q) (nth 7 q) (nth 8 q) tape))
                   (rom (s260-trained-tensors)))
                 (:instance s260-the-cache-copy-selects-its-indexed-key-or-value
                   (pc (nth 2 q)) (i (nth 4 q)) (j (nth 5 q)) (k (nth 6 q))
                   (ell (nth 7 q)) (pos (nth 8 q))
                   (ram (s260-trained-prefix-ram (nth 2 q) (nth 4 q) (nth 5 q)
                                                 (nth 6 q) (nth 7 q) (nth 8 q) tape))
                   (rom (s260-trained-tensors)))
                 (:instance acl2::s260-a-live-cache-copy-has-a-valid-source-index
                   (acl2::pc (nth 2 q)) (acl2::age (nth 3 q))
                   (acl2::i (nth 4 q)) (acl2::j (nth 5 q)) (acl2::k (nth 6 q))
                   (acl2::ell (nth 7 q)) (acl2::pos (nth 8 q)) (acl2::limit (nth 9 q)))
                 (:instance acl2::s260-every-reached-cache-copy-reads-a-signed-16-bit-model-source
                   (acl2::pc (nth 2 q)) (acl2::age (nth 3 q))
                   (acl2::i (nth 4 q)) (acl2::j (nth 5 q)) (acl2::k (nth 6 q))
                   (acl2::ell (nth 7 q)) (acl2::pos (nth 8 q)) (acl2::limit (nth 9 q))
                   (acl2::index (acl2::m5d-pc-index (nth 2 q) (nth 7 q) (nth 8 q)
                                                    (nth 4 q) (nth 5 q) (nth 6 q)))
                   (acl2::rom (s260-trained-tensors)) (acl2::tape tape)))
           :expand ((:free (x) (nth 0 x)))
           :in-theory (union-theories '(s260-trained-coordinate-transaction s260-trained-prefix-ram (:e zp)
                         s260-trained-tensors-are-the-original-trained-rom
                         member-equal (:e consp) (:e equal) (:e nth) (:e natp) car-cons cdr-cons endp atom)
                                      (theory 'minimal-theory)))))


(defun s260-cache-write-site-check (n)
  (if (zp n) t
    (and (iff (member-equal (caadr (s260-address-instruction (1- n))) '(:kc :vc))
              (member-equal (1- n) '(38 39)))
         (s260-cache-write-site-check (1- n)))))

(defthmd s260-cache-write-sites-from-the-checked-source
  (implies (and (s260-cache-write-site-check n) (natp pc) (< pc (nfix n)))
           (iff (member-equal (caadr (s260-address-instruction pc)) '(:kc :vc))
                (member-equal pc '(38 39))))
  :hints (("Goal" :induct (s260-cache-write-site-check n)
           :in-theory (union-theories '(s260-cache-write-site-check natp nfix zp) (theory 'minimal-theory)))
          ("Subgoal *1/2" :cases ((equal pc (1- n)))
           :in-theory (union-theories '(s260-cache-write-site-check natp nfix zp) (theory 'minimal-theory)))))

(defthmd s260-only-the-two-cache-copy-sites-have-cache-destinations
  (implies (and (natp pc) (< pc 104))
           (iff (member-equal (caadr (s260-address-instruction pc)) '(:kc :vc))
                (member-equal pc '(38 39))))
  :hints (("Goal" :use ((:instance s260-cache-write-sites-from-the-checked-source (n 104)))
           :in-theory (union-theories '((:e s260-cache-write-site-check) (:e nfix)) (theory 'minimal-theory)))))

(defthmd s260-reference-cache-destination-identifies-a-cache-copy-site
  (b* ((q (s260-saved-cursor prior fixed)) (tx (acl2::m5d-inflight rom s)))
    (implies (and (s260-core-matches-running-model prior fixed s rom)
                  (member-equal (car (nth 2 tx)) '(:kc :vc)))
             (member-equal (nth 2 q) '(38 39))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-cache-transaction-read-and-write-banks (bank :kc) (rx 0))
                 (:instance s260-current-reference-instruction-is-the-source-site (q (s260-saved-cursor prior fixed)))
                 (:instance s260-running-register-limits-for-bank-strobes (q (s260-saved-cursor prior fixed)))
                 (:instance s260-only-the-two-cache-copy-sites-have-cache-destinations
                   (pc (nth 2 (s260-saved-cursor prior fixed)))))
           :in-theory (union-theories '(s260-core-matches-running-model (:e bitp) (:e member-equal))
                                      (theory 'minimal-theory)))))

(defthmd s260-a-reached-first-step-cache-retirement-fits-its-port
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (ending (s260-state-after-pins segment launched fixed))
       (model (s260-reference-after-pins segment origin rom running))
       (tx (acl2::m5d-inflight rom model)) (bank (car (nth 2 tx))))
    (implies (and (s260-first-run-origin-p history rx powerup launched running origin)
                  (s260-matching-running-prefix-p segment launched fixed origin rom running)
                  (s260-core-matches-running-model ending fixed model rom)
                  (consp (acl2::tp-get :plan model))
                  (member-equal bank '(:kc :vc)))
             (signed-byte-p (s260-observed-write-width bank) (nth 3 tx))))
  :hints (("Goal" :do-not '(preprocess)
           :use (stories260k-rtl-the-live-cursor-after-the-first-step-identifies-the-transaction-in-the-trained-computation
                 (:instance s260-source-legal-registers-identify-live-coordinates
                   (q (s260-saved-cursor (s260-state-after-pins segment launched (s260-source-configuration))
                                          (s260-source-configuration))))
                 (:instance s260-reference-cache-destination-identifies-a-cache-copy-site
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (fixed (s260-source-configuration))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running))
                   (rom (s260-trained-tensors)))
                 (:instance s260-held-cache-transaction-result-fits-the-cache-word
                   (q (s260-saved-cursor (s260-state-after-pins segment launched (s260-source-configuration))
                                          (s260-source-configuration)))
                   (tape (acl2::tp-get :tape (s260-reference-after-pins segment origin (s260-trained-tensors) running)))))
           :in-theory (union-theories '(s260-first-run-origin-p s260-matching-running-prefix-p
                         s260-observed-write-width car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

; Match the scalar and cache writeback records for arbitrary first-STEP inputs.

(defthmd s260-running-inputs-suffice-for-the-first-step-cache-result-range
  (b* ((rom (s260-trained-tensors))
       (model (s260-reference-after-pins segment origin rom running))
       (tx (acl2::m5d-inflight rom model)))
    (implies (and (s260-first-run-origin-p history rx powerup launched running origin)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p (append segment (list (list 1 finish-rx))) origin rom running)
                  (member-equal (car (nth 2 tx)) '(:kc :vc)))
             (signed-byte-p (s260-observed-write-width (car (nth 2 tx))) (nth 3 tx))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-first-run-needs-only-reference-running-inputs
                   (pins (append segment (list (list 1 finish-rx)))))
                 s260-the-first-completion-edge-is-reached-with-matched-computation
                 s260-a-reached-first-step-cache-retirement-fits-its-port
                 (:instance s260-aligned-engine-has-a-plan
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (rom (s260-trained-tensors)) (fixed (s260-source-configuration))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running))))
           :in-theory (theory 'minimal-theory))))

(defthm stories260k-rtl-first-step-nonterminal-scalar-and-cache-writebacks-satisfy-v2
  (b* ((rom (s260-trained-tensors))
       (before (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
       (owner (1+ (len history))) (origin (1+ owner)) (edge (+ origin (len segment)))
       ((mv running & &) (acl2::tp-cycle (list 1 rx) owner rom before))
       (model (s260-reference-after-pins segment origin rom running))
       (p (list 1 finish-rx)) (pins (append segment (list p)))
       (tx (acl2::m5d-inflight rom model)) (bank (car (nth 2 tx)))
       (seq (append history (cons (list 1 rx) pins)))
       (record (nth edge (s260-observed-from-reset seq powerup))))
    (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset))
                  (equal (nth 1 (s260-nonrunning-actions before)) 1)
                  (bitp rx) (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p pins origin rom running)
                  (equal (acl2::tp-get :age model) (1- (acl2::tp-slot (car tx))))
                  (not (mv-nth 2 (acl2::tp-cycle p edge rom model)))
                  (or (s260-scalar-key-p bank) (member-equal bank '(:kc :vc))))
             (acl2::tp-v2-matches (list p) (list record) edge rom model)))
  :hints (("Goal" :do-not '(preprocess)
           :use (stories260k-rtl-first-step-nonterminal-writeback-record-matches-v2-at-its-destination-width
                 (:instance s260-running-inputs-suffice-for-the-first-step-cache-result-range
                   (launched (mv-nth 0 (s260-instrumented-rise
                                     (s260-state-after-pins history (s260-post-reset-state powerup)
                                                         (s260-source-configuration))
                                     (list 1 rx) (s260-source-configuration))))
                   (running (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors)
                                    (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))
                   (origin (1+ (1+ (len history))))))
           :in-theory (union-theories '(s260-first-run-origin-p) (theory 'minimal-theory))))
  :rule-classes nil)

; Check the numerical width of a literal write or a saturated value.

(defund s260-instruction-has-an-immediate-write-range (ins)
  (b* ((op (car ins)) (arg (caddr ins))
       (width (s260-observed-write-width (caadr ins))))
    (or (and (eq op :copy) (integerp arg) (signed-byte-p width arg))
        (and (eq op :sat) (consp arg) (integerp width) (<= 16 width)))))

(defthmd s260-saturating-an-integer-fits-signed-sixteen-bits
  (implies (integerp value)
           (signed-byte-p 16 (max -32768 (min 32767 value))))
  :hints (("Goal" :in-theory (enable signed-byte-p integer-range-p))))

(defthmd s260-the-first-reference-argument-is-the-literal-or-read-value
  (b* ((arg (car operands)) (value (cadar (acl2::tp-args operands env ram rom tape))))
    (and (implies (integerp arg) (equal value arg))
         (implies (consp arg) (equal value (acl2::tp-read (acl2::tp-address arg env) ram rom tape)))))
  :hints (("Goal" :cases ((consp operands)) :expand ((acl2::tp-args operands env ram rom tape))
           :in-theory (union-theories '(acl2::tp-index (:e integerp) (:e car) (:e consp) endp atom car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-decoded-constant-and-saturated-results-fit-their-write-ports
  (b* ((tx (acl2::tp-transaction (list ins env) ram rom tape))
       (width (s260-observed-write-width (car (nth 2 tx)))))
    (implies (s260-instruction-has-an-immediate-write-range ins)
             (signed-byte-p width (nth 3 tx))))
  :hints (("Goal" :do-not '(preprocess) :cases ((eq (car ins) :copy) (eq (car ins) :sat))
           :use ((:instance s260-the-first-reference-argument-is-the-literal-or-read-value (operands (cddr ins)))
                 (:instance s260-saturating-an-integer-fits-signed-sixteen-bits
                   (value (acl2::tp-read (acl2::tp-address (caddr ins) env) ram rom tape)))
                 (:instance bitops::signed-byte-p-incr
                   (a 16) (b (s260-observed-write-width (caadr ins)))
                   (x (max -32768 (min 32767 (acl2::tp-read (acl2::tp-address (caddr ins) env) ram rom tape))))))
           :in-theory (union-theories '(s260-instruction-has-an-immediate-write-range
                         s260-destination-address-bank-survives-resolution
                         acl2::tp-transaction acl2::tp-value acl2::tp-read
                         ifix natp nfix min max eq eql
                         s260-run-nth-cons (:e zp) (:e binary-+) (:e eql) (:e equal) (:e consp)
                         car-cons cdr-cons endp atom)
                                      (theory 'minimal-theory)))))

(defthmd s260-live-constant-and-saturated-results-fit-their-write-ports
  (b* ((q (s260-saved-cursor prior fixed))
       (tx (acl2::m5d-inflight rom s)))
    (implies (and (s260-core-matches-running-model prior fixed s rom)
                  (s260-instruction-has-an-immediate-write-range
                   (s260-address-instruction (nth 2 q))))
             (signed-byte-p (s260-observed-write-width (car (nth 2 tx))) (nth 3 tx))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance stories260k-rtl-all-104-source-sites-select-the-current-model-transaction-and-drive-its-opcode (rx 0))
                 (:instance s260-decoded-constant-and-saturated-results-fit-their-write-ports
                   (ins (s260-address-instruction (nth 2 (s260-saved-cursor prior fixed))))
                   (env (s260-reference-index-env
                          (nth 4 (s260-saved-cursor prior fixed)) (nth 5 (s260-saved-cursor prior fixed))
                          (nth 6 (s260-saved-cursor prior fixed)) (nth 7 (s260-saved-cursor prior fixed))
                          (nth 8 (s260-saved-cursor prior fixed))))
                   (ram (acl2::tp-get :ram s)) (tape (acl2::tp-get :tape s))))
           :in-theory (union-theories '(s260-site-transaction-for-cursor s260-model-transaction-at-source-site (:e bitp))
                                      (theory 'minimal-theory)))))

; Use these ranges in the V2 relation for the observed clock.

(defthmd s260-running-inputs-suffice-for-constant-and-saturated-result-ranges
  (b* ((rom (s260-trained-tensors))
       (model (s260-reference-after-pins segment origin rom running))
       (tx (acl2::m5d-inflight rom model)))
    (implies (and (s260-first-run-origin-p history rx powerup launched running origin)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p (append segment (list (list 1 finish-rx))) origin rom running)
                  (s260-instruction-has-an-immediate-write-range (s260-current-reference-instruction model)))
             (signed-byte-p (s260-observed-write-width (car (nth 2 tx))) (nth 3 tx))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-first-run-needs-only-reference-running-inputs
                   (pins (append segment (list (list 1 finish-rx)))))
                 s260-the-first-completion-edge-is-reached-with-matched-computation
                 (:instance s260-current-reference-instruction-is-the-source-site
                   (q (s260-saved-cursor (s260-state-after-pins segment launched (s260-source-configuration))
                                          (s260-source-configuration)))
                   (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running)))
                 (:instance s260-live-constant-and-saturated-results-fit-their-write-ports
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (fixed (s260-source-configuration))
                   (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running))))
           :in-theory (union-theories '(s260-core-matches-running-model) (theory 'minimal-theory)))))

(defthm stories260k-rtl-first-step-scalar-cache-constant-and-saturated-writebacks-satisfy-v2
  (b* ((rom (s260-trained-tensors))
       (before (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
       (owner (1+ (len history))) (origin (1+ owner)) (edge (+ origin (len segment)))
       ((mv running & &) (acl2::tp-cycle (list 1 rx) owner rom before))
       (model (s260-reference-after-pins segment origin rom running))
       (p (list 1 finish-rx)) (pins (append segment (list p)))
       (tx (acl2::m5d-inflight rom model)) (bank (car (nth 2 tx)))
       (seq (append history (cons (list 1 rx) pins)))
       (record (nth edge (s260-observed-from-reset seq powerup))))
    (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset))
                  (equal (nth 1 (s260-nonrunning-actions before)) 1)
                  (bitp rx) (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p pins origin rom running)
                  (equal (acl2::tp-get :age model) (1- (acl2::tp-slot (car tx))))
                  (not (mv-nth 2 (acl2::tp-cycle p edge rom model)))
                  (or (s260-scalar-key-p bank) (member-equal bank '(:kc :vc))
                      (s260-instruction-has-an-immediate-write-range (s260-current-reference-instruction model))))
             (acl2::tp-v2-matches (list p) (list record) edge rom model)))
  :hints (("Goal" :do-not '(preprocess)
           :use (stories260k-rtl-first-step-nonterminal-writeback-record-matches-v2-at-its-destination-width
                 stories260k-rtl-first-step-nonterminal-scalar-and-cache-writebacks-satisfy-v2
                 (:instance s260-running-inputs-suffice-for-constant-and-saturated-result-ranges
                   (launched (mv-nth 0 (s260-instrumented-rise
                                     (s260-state-after-pins history (s260-post-reset-state powerup)
                                                         (s260-source-configuration))
                                     (list 1 rx) (s260-source-configuration))))
                   (running (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors)
                                    (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))
                   (origin (1+ (1+ (len history))))))
           :in-theory (union-theories '(s260-first-run-origin-p) (theory 'minimal-theory))))
  :rule-classes nil)

; Enumerate the source sites outside the scalar, cache, literal, and saturation cases.

(defun s260-source-sites-without-a-direct-writeback-range (n)
  (if (zp n) nil
    (b* ((pc (1- n))
         (ins (s260-address-instruction pc))
         (bank (caadr ins))
         (others (s260-source-sites-without-a-direct-writeback-range pc)))
      (if (or (s260-scalar-key-p bank)
              (member-eq bank '(:kc :vc))
              (s260-instruction-has-an-immediate-write-range ins))
          others
        (cons pc others)))))

(defthmd s260-first-step-writeback-ranges-by-source-site
  (equal (s260-source-sites-without-a-direct-writeback-range 104)
         '(99 85 72 68 54 52 51 49 48 46 45 43 19 15 11 1))
  :hints (("Goal" :in-theory
           (union-theories '((:e s260-source-sites-without-a-direct-writeback-range))
                           (theory 'minimal-theory)))))
