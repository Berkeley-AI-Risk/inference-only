(in-package "SV")

(include-book "source-running-middle-records" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

; A retirement clock has no model reads or computation issue.

(defun s260-array-read-paths (banks)
  (if (endp banks) nil
    (b* (((list bank read & stored &) (car banks)))
      (if (or stored (member-eq bank '(:kc :vc)))
          (s260-array-read-paths (cdr banks))
        (cons (cons "core" read) (s260-array-read-paths (cdr banks)))))))

(defconst *s260-read-and-issue-paths*
  (append '(("tape_ram" . "CEB") ("core" "rotary_rom" . "CE")
            ("core" . "issue") ("core" . "weight_read")
            ("core" "divider" . "request_valid_i")
            ("core" "root" . "request_valid_i")
            ("core" "exponential" . "request_valid_i"))
          (s260-array-read-paths *s14-model-banks*)
          (s260-all-bank-ports '("CEB"))
          (s260-all-scalar-fetch-ports *s260-scalar-fetch-banks*)))

(defund s260-clock-disables-reads-and-issues (age)
  (s260-exact-integer-ports-p *s260-read-and-issue-paths* (s260-instrumented-ports)
    (append '(("clk" . 0) ("rst_n" . 1)) (s260-busy-core-at-age age))
    (repeat (len *s260-read-and-issue-paths*) 0)))

(defthmd s260-retirement-ages-disallow-reads-and-issues
  (implies (member-equal age '(7 127))
           (s260-clock-disables-reads-and-issues age))
  :hints (("Goal" :in-theory (union-theories '(member-equal (:e s260-clock-disables-reads-and-issues))
                                           (theory 'minimal-theory)))))

(defthmd s260-released-retirement-age-disables-reads-and-issues
  (b* (((mv & pre &) (s260-instrumented-rise prior (list 1 rx) fixed)))
    (implies (and (s260-busy-age-state-is-cropped prior)
                  (member-equal age '(7 127))
                  (equal (s260-port-values *s260-busy-age-ports* pre) (list 1 age)))
             (s260-zero-pins-p *s260-read-and-issue-paths* pre)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-released-edge-can-read-cropped-busy-and-age-directly-from-the-saved-keys
                 s260-retirement-ages-disallow-reads-and-issues
                 s260-busy-and-age-keys-are-unchanged-by-driving-released-pins
                 (:instance s260-driving-released-low-clock (before prior))
                 (:instance s260-the-busy-age-sample-values-supply-the-interior-clock-bindings
                   (env (s260-driving-env prior 0 1 rx fixed)))
                 (:instance s260-exact-integer-ports-denote
                   (paths *s260-read-and-issue-paths*) (table (s260-instrumented-ports))
                   (bindings (append '(("clk" . 0) ("rst_n" . 1)) (s260-busy-core-at-age age)))
                   (words (repeat (len *s260-read-and-issue-paths*) 0))
                   (env (s260-driving-env prior 0 1 rx fixed)))
                 (:instance s260-zero-words-imply-quiet
                   (paths *s260-read-and-issue-paths*)
                   (sample (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))))
           :in-theory (union-theories '(s260-instrumented-rise s260-busy-age-state-is-cropped
                         s260-clock-disables-reads-and-issues s260-identity-bindings-append
                         member-equal (:e true-listp) (:e natp) mv-nth (:e zp) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-matched-retirement-has-disabled-read-and-issue-pins
  (b* ((age (acl2::tp-get :age s)) (op (car (acl2::m5d-inflight rom s)))
       (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))
    (implies (and (s260-core-matches-running-model prior fixed s rom)
                  (equal age (1- (acl2::tp-slot op)))
                  (s260-busy-age-state-is-cropped prior))
             (s260-zero-pins-p *s260-read-and-issue-paths* pre)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-middle-clock-samples-the-live-reference-age
                 (:instance s260-released-retirement-age-disables-reads-and-issues (age (acl2::tp-get :age s))))
           :in-theory (union-theories '(acl2::tp-slot member-equal (:e equal) (:e unary--) (:e binary-+)
                                      (:e consp) car-cons cdr-cons endp atom)
                                      (theory 'minimal-theory)))))

(defund s260-read-and-issue-port-p (path)
  (member-equal path *s260-read-and-issue-paths*))

(defund s260-read-and-issue-ports-p (paths)
  (subsetp-equal paths *s260-read-and-issue-paths*))

(defthmd s260-inactive-read-or-issue-port-is-zero
  (implies (and (s260-read-and-issue-port-p path)
                (s260-zero-pins-p *s260-read-and-issue-paths* pre))
           (equal (s260-pin path pre) 0))
  :hints (("Goal" :use ((:instance s260-pin-in-quiet-set (paths *s260-read-and-issue-paths*) (sample pre)))
           :in-theory (enable s260-read-and-issue-port-p))))

(defthmd s260-inactive-read-or-issue-ports-are-zero
  (implies (and (s260-read-and-issue-ports-p paths)
                (s260-zero-pins-p *s260-read-and-issue-paths* pre))
           (equal (s260-port-values paths pre) (repeat (len paths) 0)))
  :hints (("Goal" :use ((:instance s260-zero-sublist (all *s260-read-and-issue-paths*)))
           :in-theory (enable s260-read-and-issue-ports-p))))

(deftheory s260-no-read-or-issue-theory
  (union-theories '(s260-inactive-read-or-issue-port-is-zero s260-inactive-read-or-issue-ports-are-zero
                     (:e s260-read-and-issue-port-p) (:e s260-read-and-issue-ports-p))
                  (theory 's260-observer-low-theory)))

(defthmd s260-disabled-local-read-ports-have-no-rows
  (implies (s260-zero-pins-p *s260-read-and-issue-paths* pre)
           (not (s260-local-bank-rows *s14-model-banks* nil pre post)))
  :hints (("Goal" :do-not-induct t
           :in-theory (union-theories '(s260-local-bank-rows (:e nth))
                                      (theory 's260-no-read-or-issue-theory)))))

(defthmd s260-disabled-cache-read-ports-have-no-rows
  (implies (and (s260-zero-pins-p *s260-read-and-issue-paths* pre)
                (member-equal unit '("kc_mem_bank" "vc_mem_bank")) (bitp half))
           (not (s260-kv-half-row bank unit half nil pre post)))
  :hints (("Goal" :cases ((equal unit "kc_mem_bank") (equal half 1))
           :in-theory (union-theories '(s260-kv-half-row bitp member-equal)
                                      (theory 's260-no-read-or-issue-theory)))))

(defthmd s260-disabled-tape-and-rom-read-ports-have-no-rows
  (implies (s260-zero-pins-p *s260-read-and-issue-paths* pre)
           (and (not (s260-tape-row nil pre post)) (not (s260-rom-rows pre post))))
  :hints (("Goal" :in-theory (union-theories '(s260-tape-row s260-rom-rows)
                                            (theory 's260-no-read-or-issue-theory)))))

(defthmd s260-disabled-read-ports-have-no-source-read-rows
  (implies (s260-zero-pins-p *s260-read-and-issue-paths* pre)
           (not (s260-source-access-rows nil pre post)))
  :hints (("Goal" :use (s260-disabled-local-read-ports-have-no-rows)
           :in-theory (union-theories '(s260-source-access-rows s260-disabled-cache-read-ports-have-no-rows
                         s260-disabled-tape-and-rom-read-ports-have-no-rows
                         (:e binary-append) (:e bitp) (:e member-equal))
                                      (theory 'minimal-theory)))))

(defthmd s260-disabled-issue-and-request-pins-have-no-source-issues
  (b* (((mv & pre post) (s260-instrumented-rise prior (list 1 rx) fixed)))
    (implies (and (bitp rx) (s260-zero-pins-p *s260-read-and-issue-paths* pre)
                  (s260-engine-busy-ports-are-binary prior fixed))
             (not (s260-issued-computation pre post))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-an-engine-cannot-launch-on-a-released-clock-without-its-request (engine :root))
                 (:instance s260-an-engine-cannot-launch-on-a-released-clock-without-its-request (engine :divider)))
           :in-theory (union-theories '(s260-issued-computation s260-engine-pin s260-engine-busy-ports-are-binary
                         (:e s260-arithmetic-prefix) (:e member-equal))
                                      (theory 's260-no-read-or-issue-theory)))))

(defthmd s260-observer-records-the-single-write-on-a-nonterminal-retirement
  (b* (((mv record &) (s260-observe-source-edge pre post edge ghost)))
    (implies (and (equal (s260-pin "rst_n" pre) 1) (equal (s260-pin "clear" pre) 0)
                  (equal (s260-pin "done" pre) 0)
                  (not (s260-source-access-rows nil pre post))
                  (not (s260-issued-computation pre post))
                  (not (s260-tape-row t pre post)) (not (eq bank :unobserved-enable))
                  (equal (s260-source-access-rows t pre post) (list (list bank address value))))
             (equal record
                    (list (list (cons :uart-tx (s260-pin-word (s260-pin "uart_tx" post) 1 nil)))
                          (list (list :write (car ghost) address value))))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-the-terminal-core-write-before-the-tape-row
                   (writes (s260-source-access-rows t pre post)) (row (list bank address value))
                   (tape (s260-tape-row t pre post))))
           :in-theory (union-theories '(s260-observe-source-edge s260-reorder-empty s260-effect-rows s260-issue-events
                         binary-append member-equal eq eql s260-append-null-of-list
                         (:e binary-+) (:e unary--) (:e zp) (:e consp) (:e len) (:e take) (:e equal)
                         (:e s260-issue-events) car-cons cdr-cons endp atom)
                                      (theory 'minimal-theory)))))

(defthmd s260-nonterminal-final-age-has-exactly-the-reference-write-effect
  (b* ((p (list 1 rx)) ((mv ref effects commit) (acl2::tp-cycle p edge rom s))
       (tx (acl2::m5d-inflight rom s)) (age (acl2::tp-get :age s)))
    (implies (and (s260-core-matches-running-model prior fixed s rom)
                  (not (s260-reference-cancel-p s)) (not commit)
                  (equal age (1- (acl2::tp-slot (car tx)))))
             (and (equal effects (list (list :write (acl2::tp-get :owner s) (nth 2 tx) (nth 3 tx))))
                  (not (acl2::tp-get :tx ref)))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-running-reference-effects-and-storage s260-reference-enqueues-no-bytes-before-commit)
           :in-theory (union-theories '(s260-core-matches-running-model s260-transaction-effects acl2::tp-slot
                         member-equal (:e <) (:e zp) (:e natp) (:e integerp) (:e equal) (:e binary-+) (:e unary--) endp atom)
                                      (theory 'minimal-theory)))))

(defthmd s260-nonterminal-retirement-record-matches-the-reference-if-the-write-row-does
  (b* ((p (list 1 rx))
       ((mv & pre post) (s260-instrumented-rise prior p fixed))
       (service (mv-nth 1 (s260-service-rise prior p fixed)))
       ((mv & & commit) (acl2::tp-cycle p edge rom s))
       (tx (acl2::m5d-inflight rom s))
       (record (mv-nth 0 (s260-observe-source-edge pre post edge ghost))))
    (implies (and (bitp rx) (s260-core-matches-running-model prior fixed s rom)
                  (s260-compute-edge-permitted-p service) (not (s260-reference-cancel-p s))
                  (equal (acl2::tp-get :age s) (1- (acl2::tp-slot (car tx)))) (not commit)
                  (s260-busy-age-state-is-cropped prior)
                  (s260-engine-busy-ports-are-binary prior fixed)
                  (equal (s260-pin "uart_tx" post) 1)
                  (equal (car ghost) (acl2::tp-get :owner s))
                  (not (eq (car (nth 2 tx)) :unobserved-enable))
                  (equal (s260-source-access-rows t pre post)
                         (list (list (car (nth 2 tx)) (nth 2 tx) (nth 3 tx)))))
             (acl2::tp-v2-matches (list p) (list record) edge rom s)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-matched-retirement-has-disabled-read-and-issue-pins
                 s260-disabled-issue-and-request-pins-have-no-source-issues
                 s260-nonterminal-final-age-has-exactly-the-reference-write-effect
                 stories260k-rtl-on-any-fault-free-running-clock-the-measured-done-is-exactly-the-reference-commit
                 s260-no-tape-write-on-a-matched-nonterminal-running-pin
                 (:instance s260-one-matching-quiet-tx-clock (p (list 1 rx)) (pins nil) (rest nil))
                 (:instance s260-running-reset-and-cancel-contacts (pins (list 1 rx)))
                 (:instance s260-same-command-contact (path "clear") (pins (list 1 rx)))
                 (:instance s260-same-command-contact (path "done") (pins (list 1 rx)))
                 (:instance s260-rst-pin-follows-input (pins (list 1 rx)))
                 (:instance s260-same-command-contact (path "rst_n") (pins (list 1 rx)))
                 (:instance s260-real-tape-write-busy-and-done-are-the-core-pins (pins (list 1 rx)))
                 (:instance s260-disabled-read-ports-have-no-source-read-rows
                   (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))
                   (post (mv-nth 2 (s260-instrumented-rise prior (list 1 rx) fixed))))
                 (:instance s260-observer-records-the-single-write-on-a-nonterminal-retirement
                   (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))
                   (post (mv-nth 2 (s260-instrumented-rise prior (list 1 rx) fixed)))
                   (bank (car (nth 2 (acl2::m5d-inflight rom s))))
                   (address (nth 2 (acl2::m5d-inflight rom s)))
                   (value (nth 3 (acl2::m5d-inflight rom s)))))
           :expand ((:free (i rom s) (acl2::tp-v2-matches nil nil i rom s))
                    (s260-tape-row t (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))
                                     (mv-nth 2 (s260-instrumented-rise prior (list 1 rx) fixed))))
           :in-theory (union-theories '(s260-compute-edge-permitted-p s260-observed-lane
                         (:e s260-original-name-p) (:e s260-pin-word) (:e true-listp) true-listp
                         (:e equal) (:e eql) (:e bitp) (:e consp) endp atom car-cons cdr-cons cons-equal)
                                      (theory 'minimal-theory)))))

; The scalar and ordinary array write ports select the current reference destination.

(defun s260-scalar-mask-correct-p (banks mask target)
  (if (endp banks) t
    (let ((entry (assoc-equal (caar banks) mask)))
      (and (consp entry)
           (equal (cdr entry) (if (equal (caar banks) target) 1 0))
           (s260-scalar-mask-correct-p (cdr banks) mask target)))))

(defund s260-observer-scalar-mask-at-pc-is-correct (pc)
  (s260-scalar-mask-correct-p *s14-scalar-bank-list* (nth pc *s260-scalar-write-masks*)
                              (caadr (s260-address-instruction pc))))

(defun s260-observer-scalar-masks-checked (n)
  (if (zp n) t
    (and (s260-observer-scalar-mask-at-pc-is-correct (1- n))
         (s260-observer-scalar-masks-checked (1- n)))))

(defthmd s260-a-checked-scalar-mask-is-correct
  (implies (and (s260-observer-scalar-masks-checked n) (natp pc) (< pc (nfix n)))
           (s260-observer-scalar-mask-at-pc-is-correct pc))
  :hints (("Goal" :induct (s260-observer-scalar-masks-checked n)
           :in-theory (union-theories '(s260-observer-scalar-masks-checked natp nfix zp)
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2" :cases ((equal pc (1- n)))
           :in-theory (union-theories '(s260-observer-scalar-masks-checked natp nfix zp)
                                      (theory 'minimal-theory)))))

(defthmd s260-all-pc-scalar-masks-are-correct
  (implies (and (natp pc) (< pc 104))
           (s260-observer-scalar-mask-at-pc-is-correct pc))
  :hints (("Goal" :use ((:instance s260-a-checked-scalar-mask-is-correct (n 104)))
           :in-theory (union-theories '((:e nfix) (:e s260-observer-scalar-masks-checked))
                                      (theory 'minimal-theory)))))

(defthmd s260-a-selected-scalar-mask-bit-is-directed-by-the-target
  (implies (and (s260-scalar-mask-correct-p banks mask target) (assoc-equal bank banks))
           (and (consp (assoc-equal bank mask))
                (equal (cdr (assoc-equal bank mask)) (if (equal bank target) 1 0))))
  :hints (("Goal" :induct (len banks)
           :in-theory (enable s260-scalar-mask-correct-p assoc-equal))))

(defthmd s260-scalar-observer-gate-at-writeback-selects-the-only-target
  (implies (and (natp pc) (< pc 104) (s260-scalar-key-p bank))
           (equal (s260-scalar-write-gate bank pc 1)
                  (if (equal bank (caadr (s260-address-instruction pc))) 1 0)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-all-pc-scalar-masks-are-correct s260-scalar-row-properties
                 (:instance s260-a-selected-scalar-mask-bit-is-directed-by-the-target
                   (banks *s14-scalar-bank-list*) (mask (nth pc *s260-scalar-write-masks*))
                   (target (caadr (s260-address-instruction pc)))))
           :in-theory (union-theories '(s260-observer-scalar-mask-at-pc-is-correct
                         s260-scalar-write-gate assoc-eq (:e eql) (:e equal))
                                      (theory 'minimal-theory)))))

(defthmd s260-observed-scalar-writeback-gate-selects-the-reference-destination
  (b* ((p (list 1 rx))
       (service (mv-nth 1 (s260-service-rise prior p fixed)))
       (pre (mv-nth 1 (s260-instrumented-rise prior p fixed)))
       (dst (nth 2 (acl2::m5d-inflight rom s))))
    (implies (and (bitp rx) (s260-scalar-key-p bank)
                  (s260-core-matches-running-model prior fixed s rom)
                  (s260-compute-edge-permitted-p service))
             (equal (s260-scalar-write-gate bank (s260-core-pin "pc" pre) (s260-core-pin "store" pre))
                    (if (and (equal (acl2::tp-get :age s) (1- (acl2::tp-slot (car (acl2::m5d-inflight rom s)))))
                             (equal bank (car dst)))
                        1 0))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-live-store-is-the-transaction-retirement
                 (:instance s260-scalar-observer-gate-at-writeback-selects-the-only-target
                   (pc (s260-core-pin "pc" (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed)))))
                 (:instance s260-same-command-contact (path '("core" . "pc")) (pins (list 1 rx)))
                 (:instance s260-same-command-contact (path '("core" . "store")) (pins (list 1 rx))))
           :in-theory (union-theories '(s260-core-pin (:e s260-original-name-p)
                         s260-quiet-scalar-store (:e eql) (:e equal))
                                      (theory 'minimal-theory)))))

(defthmd s260-ordinary-observer-write-ports-are-the-bank-controls
  (implies (s260-ordinary-description bank)
           (and (equal (cadr (s260-ordinary-controls bank pre))
                       (s260-core-pin (caddr (assoc-equal bank *s14-model-banks*)) pre))
                (equal (cadr (s260-ordinary-address-pair bank pre))
                       (s260-core-pin (caddr (assoc-equal bank *s14-bank-address-ports*)) pre))))
  :hints (("Goal" :cases ((equal bank :x) (equal bank :n) (equal bank :q) (equal bank :k)
                          (equal bank :v) (equal bank :out) (equal bank :score) (equal bank :prob)
                          (equal bank :max) (equal bank :sum) (equal bank :att) (equal bank :gate)
                          (equal bank :up) (equal bank :logit))
           :in-theory (union-theories '(s260-ordinary-description s260-ordinary-controls
                         s260-ordinary-address-pair s260-core-pin s260-pin s260-port-values
                         (:e s260-array-port-paths) (:e assoc-equal) s260-run-nth-cons assoc-equal eq
                         (:e zp) (:e binary-+) (:e car) (:e cdr) (:e nth) (:e equal) (:e consp)
                         endp atom car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-ordinary-writeback-gate-and-address-are-the-reference-destination
  (b* ((p (list 1 rx))
       (service (mv-nth 1 (s260-service-rise prior p fixed)))
       (pre (mv-nth 1 (s260-instrumented-rise prior p fixed)))
       (tx (acl2::m5d-inflight rom s))
       (dst (nth 2 tx))
       (age (acl2::tp-get :age s)))
    (implies (and (bitp rx) (s260-ordinary-description bank)
                  (s260-core-matches-running-model prior fixed s rom)
                  (s260-compute-edge-permitted-p service))
             (and (equal (s260-core-pin (caddr (assoc-equal bank *s14-model-banks*)) pre)
                         (if (and (equal age (1- (acl2::tp-slot (car tx)))) (equal bank (car dst))) 1 0))
                  (implies (equal bank (car dst))
                           (equal (s260-address-from-pins bank
                                    (s260-core-pin (caddr (assoc-equal bank *s14-bank-address-ports*)) pre)) dst)))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-ordinary-requests-on-the-real-transaction s260-ordinary-address-word-pair-on-running-machine
                 (:instance s260-selected-scratch-request-bits (tx (acl2::m5d-inflight rom s)) (age (acl2::tp-get :age s)))
                 s260-ordinary-port-group-exists-in-the-source
                 (:instance s260-original-groups-on-both-edges
                   (paths (s260-array-port-paths (car (s260-ordinary-description bank)))) (pins (list 1 rx)))
                 (:instance s260-ordinary-observer-write-ports-are-the-bank-controls
                   (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))))
           :in-theory (union-theories '(s260-ordinary-controls s260-ordinary-address-pair bitp (:e equal) (:e bitp))
                                      (theory 'minimal-theory)))))

(defund s260-local-write-width (bank)
  (if (s260-scalar-key-p bank)
      (s260-scalar-width bank)
    (cadr (s260-ordinary-description bank))))

(defthmd s260-local-bank-metadata-from-actual-model-bank-list
  (implies (member-equal row *s14-model-banks*)
           (b* ((bank (car row)))
             (and (equal (assoc-equal bank *s14-model-banks*) row)
                  (not (eq bank :unobserved-enable))
                  (implies (not (member-eq bank '(:kc :vc)))
                           (and (or (s260-scalar-key-p bank) (s260-ordinary-description bank))
                                (equal (cadr (cdr (assoc-equal bank *s14-operand-ports*)))
                                       (s260-local-write-width bank))
                                (posp (s260-local-write-width bank))
                                (<= (s260-local-write-width bank) 64)
                                (iff (nth 3 row) (s260-scalar-key-p bank))
                                (implies (s260-scalar-key-p bank)
                                         (equal (nth 3 row) (s260-scalar-output-name bank nil))))))))
  :hints (("Goal" :in-theory (union-theories '(member-equal s260-local-write-width
                         (:e s260-scalar-key-p) (:e s260-ordinary-description) (:e s260-scalar-width)
                         (:e s260-scalar-output-name) (:e assoc-equal) (:e nth) (:e posp)
                         (:e equal) (:e <) (:e consp) car-cons cdr-cons endp atom)
                                      (theory 'minimal-theory)))))

(defthmd s260-sign-observer-ignores-bits-above-the-port-width
  (implies (natp width)
           (equal (s260-pin-word (4vec-concat width value 0) width t)
                  (s260-pin-word value width t)))
  :hints (("Goal"
           :in-theory (enable s260-pin-word 4vec-part-select 4vec-rsh 4vec-shift-core
                              4vec-zero-ext 4vec-concat 4vec 4vec->upper 4vec->lower
                              2vec-p 2vec->val logapp))))

(defthmd s260-retiring-result-on-the-observer-is-the-reference-encoding
  (b* ((p (list 1 rx))
       (service (mv-nth 1 (s260-service-rise prior p fixed)))
       (pre (mv-nth 1 (s260-instrumented-rise prior p fixed)))
       (tx (acl2::m5d-inflight rom s))
       (age (acl2::tp-get :age s)))
    (implies (and (equal age (1- (acl2::tp-slot (car tx))))
                  (s260-completed-result-agrees service tx age))
             (equal (s260-core-pin "result" pre) (loghead 64 (nth 3 tx)))))
  :hints (("Goal" :use ((:instance s260-handshake-and-result-are-original-observations
                          (pins (list 1 rx))))
           :in-theory (union-theories '(s260-completed-result-agrees)
                                      (theory 'minimal-theory)))))

(defthmd s260-retiring-scalar-value-is-observed-from-the-physical-register
  (b* ((p (list 1 rx))
       (service (mv-nth 1 (s260-service-rise prior p fixed)))
       (post (mv-nth 2 (s260-instrumented-rise prior p fixed)))
       (tx (acl2::m5d-inflight rom s))
       (age (acl2::tp-get :age s))
       (width (s260-scalar-width bank)))
    (implies (and (bitp rx) (s260-scalar-key-p bank)
                  (s260-core-matches-running-model prior fixed s rom)
                  (s260-compute-edge-permitted-p service)
                  (equal age (1- (acl2::tp-slot (car tx))))
                  (equal bank (car (nth 2 tx)))
                  (s260-completed-result-agrees service tx age))
             (equal (s260-pin-word (s260-scalar-sampled-word bank nil post) width t)
                    (s260-pin-word (loghead 64 (nth 3 tx)) width t))))
  :hints (("Goal" :do-not '(preprocess)
           :use (stories260k-rtl-each-of-the-nine-running-scalars-captures-the-selected-operand-and-stores-only-its-reference-directed-result
                 s260-scalar-row-properties
                 (:instance s260-selected-scalar-is-the-instrumented-register (operandp nil) (pins (list 1 rx)))
                 (:instance s260-sign-observer-ignores-bits-above-the-port-width
                   (width (s260-scalar-width bank))
                   (value (loghead 64 (nth 3 (acl2::m5d-inflight rom s))))))
           :in-theory (union-theories '(s260-completed-result-agrees posp natp)
                                      (theory 'minimal-theory)))))

(defthmd s260-local-write-row-of-one-model-bank
  (b* ((bank (car row)) (p (list 1 rx))
       (service (mv-nth 1 (s260-service-rise prior p fixed)))
       ((mv & pre post) (s260-instrumented-rise prior p fixed))
       (tx (acl2::m5d-inflight rom s))
       (age (acl2::tp-get :age s)) (dst (nth 2 tx))
       (bits (s260-pin-word (loghead 64 (nth 3 tx)) (s260-local-write-width bank) t)))
    (implies (and (bitp rx) (member-equal row *s14-model-banks*)
                  (s260-core-matches-running-model prior fixed s rom)
                  (s260-compute-edge-permitted-p service)
                  (equal age (1- (acl2::tp-slot (car tx))))
                  (s260-completed-result-agrees service tx age))
             (equal (s260-local-bank-rows (list row) t pre post)
                    (and (not (member-eq bank '(:kc :vc)))
                         (equal bank (car dst))
                         (list (list bank dst bits))))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-local-bank-metadata-from-actual-model-bank-list
                 (:instance s260-active-scalar-destination-is-a-singleton-key (bank (car row)))
                 (:instance s260-retiring-scalar-value-is-observed-from-the-physical-register (bank (car row)))
                 s260-retiring-result-on-the-observer-is-the-reference-encoding
                 (:instance s260-observed-scalar-writeback-gate-selects-the-reference-destination (bank (car row)))
                 (:instance s260-ordinary-writeback-gate-and-address-are-the-reference-destination (bank (car row))))
           :expand ((:free (pre post) (s260-local-bank-rows (list row) t pre post))
                    (:free (pre post) (s260-local-bank-rows nil t pre post))
                    (s260-scalar-sampled-word (car row) nil (mv-nth 2 (s260-instrumented-rise prior (list 1 rx) fixed))))
           :in-theory (union-theories '(s260-local-write-width s260-observed-lane s260-local-bank-rows
                         s260-scalar-sampled-word (:e s260-scalar-key-p) (:e s260-ordinary-description)
                         (:e s260-scalar-output-name) (:e nth) (:e assoc-eq) (:e assoc-equal)
                         member-equal eq eql binary-append (:e binary-append) (:e equal) (:e consp) (:e cons)
                         endp atom car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-local-write-rows-split-at-the-first-bank
  (implies (consp banks)
           (equal (s260-local-bank-rows banks t pre post)
                  (append (s260-local-bank-rows (list (car banks)) t pre post)
                          (s260-local-bank-rows (cdr banks) t pre post))))
  :hints (("Goal" :expand ((s260-local-bank-rows banks t pre post)
                          (s260-local-bank-rows (list (car banks)) t pre post))
           :in-theory (enable binary-append))))

(defthmd s260-model-bank-subset-splits-at-the-first-bank
  (implies (and (consp banks) (subsetp-equal banks all))
           (and (member-equal (car banks) all) (subsetp-equal (cdr banks) all)))
  :hints (("Goal" :in-theory (enable subsetp-equal))))

(defthmd s260-storage-bank-membership-splits-at-the-first-row
  (implies (consp banks)
           (iff (member-equal bank (strip-cars banks))
                (or (equal bank (caar banks)) (member-equal bank (strip-cars (cdr banks))))))
  :hints (("Goal" :in-theory (enable strip-cars member-equal))))

(defthmd s260-distinct-bank-names-stay-distinct-in-the-tail
  (implies (and (consp banks) (no-duplicatesp-equal (strip-cars banks)))
           (and (not (member-equal (caar banks) (strip-cars (cdr banks))))
                (no-duplicatesp-equal (strip-cars (cdr banks)))))
  :hints (("Goal" :in-theory (enable no-duplicatesp-equal strip-cars))))

(defthmd s260-local-write-rows-follow-the-unique-reference-destination
  (b* ((p (list 1 rx))
       (service (mv-nth 1 (s260-service-rise prior p fixed)))
       ((mv & pre post) (s260-instrumented-rise prior p fixed))
       (tx (acl2::m5d-inflight rom s)) (dst (nth 2 tx)) (bank (car dst))
       (age (acl2::tp-get :age s))
       (bits (s260-pin-word (loghead 64 (nth 3 tx)) (s260-local-write-width bank) t)))
    (implies (and (bitp rx) (subsetp-equal banks *s14-model-banks*)
                  (no-duplicatesp-equal (strip-cars banks))
                  (s260-core-matches-running-model prior fixed s rom)
                  (s260-compute-edge-permitted-p service)
                  (equal age (1- (acl2::tp-slot (car tx))))
                  (s260-completed-result-agrees service tx age))
             (equal (s260-local-bank-rows banks t pre post)
                    (and (not (member-eq bank '(:kc :vc)))
                         (member-equal bank (strip-cars banks))
                         (list (list bank dst bits))))))
  :hints (("Goal" :induct (len banks)
           :in-theory (union-theories '(len) (theory 'minimal-theory)))
          ("Subgoal *1/1" :do-not '(preprocess)
           :use ((:instance s260-local-write-row-of-one-model-bank (row (car banks)))
                 (:instance s260-model-bank-subset-splits-at-the-first-bank (all *s14-model-banks*))
                 (:instance s260-storage-bank-membership-splits-at-the-first-row
                   (bank (car (nth 2 (acl2::m5d-inflight rom s)))))
                 s260-distinct-bank-names-stay-distinct-in-the-tail
                 (:instance s260-local-write-rows-split-at-the-first-bank
                   (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))
                   (post (mv-nth 2 (s260-instrumented-rise prior (list 1 rx) fixed)))))
           :in-theory (union-theories '(binary-append s260-append-null-of-list
                         (:e consp) (:e equal) (:e cons) endp atom car-cons cdr-cons)
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :expand ((s260-local-bank-rows banks t
                      (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))
                      (mv-nth 2 (s260-instrumented-rise prior (list 1 rx) fixed))))
           :in-theory (union-theories '(strip-cars member-equal endp atom)
                                      (theory 'minimal-theory)))))

; Recover one cache write from the measured enables, addresses and data of all its bit planes.

(defthmd s260-cache-plane-write-contact-values
  (b* ((p (list 1 rx))
       (service (mv-nth 1 (s260-service-rise prior p fixed)))
       (pre (mv-nth 1 (s260-instrumented-rise prior p fixed)))
       (prefix (s260-plane-path (s260-kv-memory-unit bank) half plane))
       ((list & we) (s260-port-values (s260-cache-bank-enable-paths bank) pre))
       ((list & wa) (s260-port-values (s260-cache-bank-address-paths bank) pre)))
    (implies (and (bitp rx) (member-eq bank '(:kc :vc)) (bitp half)
                  (natp plane) (< plane 16)
                  (s260-core-matches-running-model prior fixed s rom)
                  (s260-compute-edge-permitted-p service))
             (equal (s260-port-values (s260-child-paths prefix '("CEA" "ADA" "DI")) pre)
                    (list (s260-half-qualified-cache-enable we wa half)
                          (4vec-zero-ext 14 wa)
                          (4vec-part-select plane 1 (s260-core-pin "result" pre))))))
  :hints (("Goal" :cases ((equal bank :kc)) :do-not '(preprocess)
           :use (stories260k-rtl-running-reference-keeps-the-cache-plane-controls-in-range
                 (:instance s260-named-plane-of-either-cache-half-is-checked (i plane))
                 (:instance s260-measured-cache-plane-inputs-denote
                   (pins (list 1 rx))
                   (prefix (s260-plane-path (s260-kv-memory-unit bank) half plane))))
           :in-theory (union-theories '(s260-expected-cache-plane-inputs s260-plane-path
                         s260-cache-plane-gate-inputs s260-kv-memory-unit
                         s260-cache-bank-enable-paths s260-cache-bank-address-paths
                         s260-cache-read-enable-pin s260-cache-write-enable-pin s260-kv-field
                         s260-child-paths s260-port-values s260-run-nth-cons nfix natp member-equal
                         (:e zp) (:e binary-+) (:e nth)
                         (:e consp) (:e equal) (:e cons) (:e append) car-cons cdr-cons cons-equal
                         binary-append endp atom)
                                      (theory 'minimal-theory)))))

(defthmd s260-select-integer-bit-for-the-cache-word
  (implies (and (integerp word) (natp plane))
           (equal (4vec-part-select plane 1 word) (loghead 1 (logtail plane word))))
  :hints (("Goal" :in-theory (e/d (4vec-part-select 4vec-rsh 4vec-shift-core 4vec-zero-ext
                         4vec 2vec-p 2vec->val 4vec->upper 4vec->lower 4vec-p-when-integerp)
                        (loghead logtail)))))

(defun s260-cache-plane-field-paths (count start unit half field)
  (declare (xargs :measure (nfix count)))
  (if (zp count) nil
    (cons (append (s260-plane-path unit half (nfix start)) field)
          (s260-cache-plane-field-paths (1- count) (1+ (nfix start)) unit half field))))

(defthmd s260-cache-plane-field-paths-use-observer-order
  (implies (and (member-equal unit '("kc_mem_bank" "vc_mem_bank"))
                (member-equal field '("CEA" "ADA" "DI")) (bitp half))
           (equal (s260-cache-plane-field-paths 16 0 unit half field)
                  (s260-bank-plane-ports 16 unit half (list field))))
  :hints (("Goal" :cases ((equal unit "kc_mem_bank") (equal half 0))
           :in-theory (union-theories '(member-equal bitp (:e s260-cache-plane-field-paths)
                                        (:e s260-bank-plane-ports) (:e equal) (:e cons) (:e consp)
                                        car-cons cdr-cons endp atom)
                                      (theory 'minimal-theory)))))

(defthmd s260-released-cache-write-contacts-in-observer-order
  (b* ((p (list 1 rx))
       (service (mv-nth 1 (s260-service-rise prior p fixed)))
       (pre (mv-nth 1 (s260-instrumented-rise prior p fixed)))
       (unit (s260-kv-memory-unit bank))
       ((list & we) (s260-port-values (s260-cache-bank-enable-paths bank) pre))
       ((list & wa) (s260-port-values (s260-cache-bank-address-paths bank) pre))
       (word (s260-core-pin "result" pre)))
    (implies (and (bitp rx) (member-eq bank '(:kc :vc)) (bitp half)
                  (natp start) (<= (+ start (nfix count)) 16)
                  (s260-core-matches-running-model prior fixed s rom)
                  (s260-compute-edge-permitted-p service))
             (and (equal (s260-port-values (s260-cache-plane-field-paths count start unit half "CEA") pre)
                         (repeat (nfix count) (s260-half-qualified-cache-enable we wa half)))
                  (equal (s260-port-values (s260-cache-plane-field-paths count start unit half "ADA") pre)
                         (repeat (nfix count) (4vec-zero-ext 14 wa)))
                  (implies (integerp word)
                           (equal (s260-port-values (s260-cache-plane-field-paths count start unit half "DI") pre)
                                  (s260-word-bits-in-cache-plane-order count start word))))))
  :hints (("Goal" :induct (s260-cache-plane-field-paths count start (s260-kv-memory-unit bank) half "CEA")
           :in-theory (union-theories '(s260-cache-plane-field-paths zp nfix natp)
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2" :do-not '(preprocess)
           :use ((:instance s260-cache-plane-write-contact-values (plane start))
                 (:instance s260-select-integer-bit-for-the-cache-word
                   (plane start) (word (s260-core-pin "result"
                                         (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))))
           :in-theory (union-theories '(s260-cache-plane-field-paths s260-word-bits-in-cache-plane-order
                         s260-child-paths s260-port-values repeat nfix natp zp
                         (:e cons) (:e consp) (:e equal) car-cons cdr-cons cons-equal endp atom)
                                      (theory 'minimal-theory)))
          ("Subgoal *1/1"
           :in-theory (union-theories '(s260-cache-plane-field-paths s260-word-bits-in-cache-plane-order
                          repeat s260-port-values nfix zp endp atom)
                                      (theory 'minimal-theory)))))

(defthmd s260-common-cache-enable-is-the-uniform-bit
  (implies (bitp bit)
           (equal (s260-common-enable (repeat 16 bit)) bit))
  :hints (("Goal" :in-theory (enable bitp s260-common-enable))))

(defthmd s260-removing-a-repeated-list-entry-empties-the-list
  (equal (remove-equal item (repeat count item)) nil)
  :hints (("Goal" :induct (repeat count item) :in-theory (enable repeat remove-equal))))

(defthmd s260-common-cache-address-is-the-uniform-address
  (equal (s260-common-value (repeat 16 address)) address)
  :hints (("Goal" :in-theory (enable s260-common-value repeat s260-removing-a-repeated-list-entry-empties-the-list))))

(defthmd s260-cache-write-half-qualifier-is-a-bit
  (bitp (s260-half-qualified-cache-enable enable address half))
  :hints (("Goal" :in-theory (enable s260-half-qualified-cache-enable bitp))))

(defthmd s260-cache-low-sixteen-bits-are-a-natural
  (natp (loghead 16 word))
  :hints (("Goal" :use ((:instance bitops::unsigned-byte-p-of-loghead (size 16) (size1 16) (i word)))
           :in-theory (union-theories '(unsigned-byte-p integer-range-p natp (:e nfix) (:e integerp) (:e <))
                                      (theory 'minimal-theory)))))

(defthmd s260-cache-write-half-row-decodes-the-measured-ports
  (b* ((p (list 1 rx))
       (service (mv-nth 1 (s260-service-rise prior p fixed)))
       ((mv & pre post) (s260-instrumented-rise prior p fixed))
       (unit (s260-kv-memory-unit bank))
       ((list & we) (s260-port-values (s260-cache-bank-enable-paths bank) pre))
       ((list & wa) (s260-port-values (s260-cache-bank-address-paths bank) pre))
       (word (s260-core-pin "result" pre))
       (local-address (4vec-zero-ext 14 wa)))
    (implies (and (bitp rx) (member-eq bank '(:kc :vc)) (bitp half) (integerp word)
                  (s260-core-matches-running-model prior fixed s rom)
                  (s260-compute-edge-permitted-p service))
             (equal (s260-kv-half-row bank unit half t pre post)
                    (s260-observed-lane (s260-half-qualified-cache-enable we wa half)
                      bank
                      (s260-address-from-pins bank
                        (if (and (natp local-address) (< local-address 16384))
                            (+ local-address (* 16384 half))
                          :unobserved))
                      (logext 16 word)))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-released-cache-write-contacts-in-observer-order (count 16) (start 0))
                 (:instance s260-cache-plane-field-paths-use-observer-order
                   (unit (s260-kv-memory-unit bank)) (field "CEA"))
                 (:instance s260-cache-plane-field-paths-use-observer-order
                   (unit (s260-kv-memory-unit bank)) (field "ADA"))
                 (:instance s260-cache-plane-field-paths-use-observer-order
                   (unit (s260-kv-memory-unit bank)) (field "DI"))
                 (:instance s260-cache-low-sixteen-bits-are-a-natural
                   (word (s260-core-pin "result" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))))
                 (:instance s260-binary-plane-bits-reconstruct-the-observed-word
                   (n 16) (start 0)
                   (word (s260-core-pin "result" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))))
           :in-theory (union-theories '(s260-kv-half-row s260-kv-memory-unit
                         s260-cache-write-half-qualifier-is-a-bit
                         s260-common-cache-enable-is-the-uniform-bit
                         s260-common-cache-address-is-the-uniform-address
                         bitops::cancel-loghead-under-logext bitops::unsigned-byte-p-of-loghead
                         bitops::logtail-of-0-i acl2::ifix-when-integerp (:e posp) (:e <) (:e natp)
                         natp unsigned-byte-p integer-range-p
                         bitp member-equal
                         (:e nfix) (:e integerp) (:e equal) (:e logtail)
                         (:e binary-+) (:e consp) endp atom car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(fgl::def-fgl-thm s260-cache-address-fields-decode-at-physical-widths
  (b* ((flat (logapp 5 index (logapp 7 position layer))))
    (implies (and (unsigned-byte-p 3 layer) (unsigned-byte-p 7 position)
                  (unsigned-byte-p 5 index))
             (and (equal (logtail 12 flat) layer)
                  (equal (loghead 7 (logtail 5 flat)) position)
                  (equal (loghead 5 flat) index))))
  :rule-classes nil)

(defthmd s260-cache-flat-address-is-the-three-fields-concatenated
  (implies (and (unsigned-byte-p 3 layer) (unsigned-byte-p 7 position)
                (unsigned-byte-p 5 index))
           (equal (logapp 5 index (logapp 7 position layer))
                  (+ (* 4096 layer) (* 32 position) index)))
  :hints (("Goal" :in-theory (enable logapp acl2::loghead-identity))))

(defthmd s260-cache-write-address-arithmetic-decodes-all-three-fields
  (b* ((flat (+ (* 4096 layer) (* 32 position) index)))
    (implies (and (unsigned-byte-p 3 layer) (unsigned-byte-p 7 position)
                  (unsigned-byte-p 5 index))
             (and (equal (floor flat 4096) layer)
                  (equal (mod (floor flat 32) 128) position)
                  (equal (mod flat 32) index))))
  :hints (("Goal" :use (s260-cache-address-fields-decode-at-physical-widths
                 s260-cache-flat-address-is-the-three-fields-concatenated
                 (:instance bitops::floor-to-logtail (n 12) (i (+ (* 4096 layer) (* 32 position) index)))
                 (:instance bitops::floor-to-logtail (n 5) (i (+ (* 4096 layer) (* 32 position) index)))
                 (:instance bitops::mod-to-loghead (n 5) (i (+ (* 4096 layer) (* 32 position) index)))
                 (:instance bitops::mod-to-loghead (n 7) (i (floor (+ (* 4096 layer) (* 32 position) index) 32))))
           :in-theory (union-theories '(unsigned-byte-p integer-range-p
                         (:type-prescription acl2::logtail-type) (:e ash) (:e <) (:e expt) (:e integerp))
                                      (theory 'minimal-theory)))))

(defthmd s260-cache-write-logical-address-round-trip
  (implies (s260-cache-address-p addr)
           (equal (s260-address-from-pins (car addr) (s14-flat-address addr)) addr))
  :hints (("Goal" :use (s260-cache-logical-key-is-a-four-tuple
                        (:instance s260-cache-write-address-arithmetic-decodes-all-three-fields
                          (layer (nth 1 addr)) (position (nth 2 addr)) (index (nth 3 addr))))
           :in-theory (union-theories '(s260-address-from-pins s260-cache-address-p s14-flat-address
                              member-equal natp eq eql unsigned-byte-p integer-range-p
                              (:e equal) (:e expt) (:e <) car-cons cdr-cons endp atom)
                                      (theory 'minimal-theory)))))

(defthmd s260-cache-write-local-address-and-half-reconstruct-the-pin-address
  (implies (unsigned-byte-p 15 address)
           (equal (+ (4vec-zero-ext 14 address) (* 16384 (4vec-part-select 14 1 address)))
                  address))
  :hints (("Goal" :use ((:instance s260-any-known-physical-cache-address-has-a-binary-local-address (a address))
                        (:instance s260-cache-upper-address-bit-denotes-for-binary-addresses (addr address))
                        (:instance bitops::logapp-of-logtail (n 14) (x address))
                        (:instance bitops::unsigned-byte-p-of-logtail (size1 1) (size 14) (i address)))
           :in-theory (e/d (logapp acl2::loghead-identity unsigned-byte-p integer-range-p)
                            (bitops::logapp-of-logtail bitops::loghead-1-of-logtail)))))

(defun s260-instruction-store-banks (instructions)
  (if (endp instructions) nil
    (cons (caadar instructions) (s260-instruction-store-banks (cdr instructions)))))

(defthmd s260-each-decoded-store-has-a-known-bank
  (implies (and (natp pc) (< pc (len instructions))
                (subsetp-equal (s260-instruction-store-banks instructions) banks))
           (member-equal (caadr (nth pc instructions)) banks))
  :hints (("Goal" :induct (nth pc instructions)
           :in-theory (enable s260-instruction-store-banks nth len subsetp-equal))))

(defthmd s260-active-reference-write-selects-a-known-destination-bank
  (b* ((tx (acl2::m5d-inflight rom s)))
    (implies (s260-core-matches-running-model prior fixed s rom)
             (and (member-equal (car (nth 2 tx)) (strip-cars *s14-model-banks*))
                  (not (eq (car (nth 2 tx)) :unobserved-enable)))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-cache-transaction-read-and-write-banks (bank :kc) (rx 0))
                 (:instance s260-current-reference-instruction-is-the-source-site (q (s260-saved-cursor prior fixed)))
                 (:instance s260-running-register-limits-for-bank-strobes (q (s260-saved-cursor prior fixed)))
                 (:instance s260-each-decoded-store-has-a-known-bank
                   (pc (nth 2 (s260-saved-cursor prior fixed))) (instructions *s14-pc-insns*)
                   (banks (strip-cars *s14-model-banks*))))
           :in-theory (union-theories '(s260-core-matches-running-model s260-address-instruction
                         (:e len) (:e bitp) (:e strip-cars) (:e s260-instruction-store-banks)
                         (:e subsetp-equal) (:e member-equal) (:e equal))
                                      (theory 'minimal-theory)))))

(defthmd s260-retiring-cache-half-observes-only-its-reference-destination
  (b* ((p (list 1 rx))
       (service (mv-nth 1 (s260-service-rise prior p fixed)))
       ((mv & pre post) (s260-instrumented-rise prior p fixed))
       (tx (acl2::m5d-inflight rom s)) (dst (nth 2 tx))
       (age (acl2::tp-get :age s)))
    (implies (and (bitp rx) (member-eq bank '(:kc :vc)) (bitp half)
                  (s260-core-matches-running-model prior fixed s rom)
                  (s260-compute-edge-permitted-p service)
                  (equal age (1- (acl2::tp-slot (car tx))))
                  (s260-completed-result-agrees service tx age))
             (equal (s260-kv-half-row bank (s260-kv-memory-unit bank) half t pre post)
                    (and (equal bank (car dst))
                         (equal half (4vec-part-select 14 1 (s14-flat-address dst)))
                         (list (list bank dst (logext 16 (nth 3 tx))))))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-cache-write-half-row-decodes-the-measured-ports
                 s260-retiring-result-on-the-observer-is-the-reference-encoding
                 (:instance bitops::cancel-loghead-under-logext
                   (m 16) (n 64) (x (nth 3 (acl2::m5d-inflight rom s))))
                 stories260k-rtl-cache-requests-and-addresses-follow-the-running-reference-transaction
                 s260-live-reference-cache-keys-are-in-range
                 (:instance s260-cache-write-logical-address-round-trip (addr (nth 2 (acl2::m5d-inflight rom s))))
                 (:instance s260-in-range-cache-address-fits-the-physical-address-pins (addr (nth 2 (acl2::m5d-inflight rom s))))
                 (:instance s260-any-known-physical-cache-address-has-a-binary-local-address
                   (a (s14-flat-address (nth 2 (acl2::m5d-inflight rom s)))))
                 (:instance s260-cache-write-local-address-and-half-reconstruct-the-pin-address
                   (address (s14-flat-address (nth 2 (acl2::m5d-inflight rom s))))))
           :in-theory (union-theories '(s260-half-qualified-cache-enable s260-observed-lane
                         bitops::cancel-loghead-under-logext s14-b bitp eq eql member-equal
                         acl2::unicity-of-0 (:e posp) (:e nfix) (:e <) (:e equal) (:e expt) (:type-prescription acl2::loghead-type) car-cons cdr-cons endp atom
                         unsigned-byte-p integer-range-p natp)
                                      (theory 'minimal-theory)))))

; At the destination width, the only memory event is the reference store.

(defund s260-observed-write-width (bank)
  (if (member-eq bank '(:kc :vc))
      16
    (s260-local-write-width bank)))

(defthmd s260-observing-the-encoded-retirement-gives-the-signed-port-value
  (implies (and (posp width) (<= width 64) (integerp value))
           (equal (s260-pin-word (loghead 64 value) width t) (logext width value)))
  :hints (("Goal" :use ((:instance s260-sign-observer-ignores-bits-above-the-port-width
                          (value (loghead 64 value)))
                        s260-retiring-64-bit-word-supplies-the-lower-bits-of-the-destination
                        (:instance s260-observing-a-signed-word-restores-its-exact-value
                          (value (logext width value))))
           :in-theory (union-theories '(bitops::cancel-logext-under-loghead
                         bitops::signed-byte-p-of-logext
                         posp natp acl2::ifix-when-integerp acl2::ifix-when-not-integerp)
                                      (theory 'minimal-theory)))))

(defthmd s260-selected-retirement-destination-width-is-a-physical-width
  (implies (member-equal bank (strip-cars *s14-model-banks*))
           (and (posp (s260-observed-write-width bank)) (<= (s260-observed-write-width bank) 64)))
  :hints (("Goal" :in-theory (union-theories '(s260-observed-write-width s260-local-write-width member-equal
                         (:e strip-cars) (:e s260-scalar-key-p) (:e s260-scalar-width) (:e s260-ordinary-description)
                         (:e posp) (:e <) (:e equal) (:e consp) car-cons cdr-cons endp atom)
                                      (theory 'minimal-theory)))))

(defthmd s260-nonterminal-running-clock-has-no-tape-write-row
  (b* ((p (list 1 rx))
       (service (mv-nth 1 (s260-service-rise prior p fixed)))
       ((mv & pre post) (s260-instrumented-rise prior p fixed)))
    (implies (and (bitp rx) (s260-core-matches-running-model prior fixed s rom)
                  (s260-compute-edge-permitted-p service) (not (s260-reference-cancel-p s))
                  (not (mv-nth 2 (acl2::tp-cycle p edge rom s))))
             (not (s260-tape-row t pre post))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-no-tape-write-on-a-matched-nonterminal-running-pin)
           :in-theory (union-theories '(s260-tape-row s260-observed-lane (:e eql) (:e equal))
                                      (theory 'minimal-theory)))))

(defthmd s260-a-retiring-cache-bank-has-only-one-observed-write-across-its-two-halves
  (b* ((p (list 1 rx))
       (service (mv-nth 1 (s260-service-rise prior p fixed)))
       ((mv & pre post) (s260-instrumented-rise prior p fixed))
       (tx (acl2::m5d-inflight rom s)) (dst (nth 2 tx))
       (age (acl2::tp-get :age s)) (unit (s260-kv-memory-unit bank)))
    (implies (and (bitp rx) (member-eq bank '(:kc :vc))
                  (s260-core-matches-running-model prior fixed s rom)
                  (s260-compute-edge-permitted-p service)
                  (equal age (1- (acl2::tp-slot (car tx))))
                  (s260-completed-result-agrees service tx age))
             (equal (append (s260-kv-half-row bank unit 0 t pre post)
                            (s260-kv-half-row bank unit 1 t pre post))
                    (and (equal bank (car dst)) (list (list bank dst (logext 16 (nth 3 tx))))))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-retiring-cache-half-observes-only-its-reference-destination (half 0))
                 (:instance s260-retiring-cache-half-observes-only-its-reference-destination (half 1))
                 s260-live-reference-cache-keys-are-in-range
                 (:instance s260-in-range-cache-address-fits-the-physical-address-pins
                   (addr (nth 2 (acl2::m5d-inflight rom s))))
                 (:instance s260-cache-physical-address-is-the-half-and-its-local-offset
                   (a (s14-flat-address (nth 2 (acl2::m5d-inflight rom s))))
                   (b (s14-flat-address (nth 2 (acl2::m5d-inflight rom s))))))
           :in-theory (union-theories '(bitp member-equal binary-append (:e bitp) (:e equal)
                         (:e consp) car-cons cdr-cons endp atom)
                                      (theory 'minimal-theory)))))


(defthmd s260-source-write-rows-group-ordinary-cache-and-tape-accesses
  (equal (s260-source-access-rows t pre post)
         (append (s260-local-bank-rows *s14-model-banks* t pre post)
                 (append (s260-kv-half-row :kc "kc_mem_bank" 0 t pre post)
                         (s260-kv-half-row :kc "kc_mem_bank" 1 t pre post))
                 (append (s260-kv-half-row :vc "vc_mem_bank" 0 t pre post)
                         (s260-kv-half-row :vc "vc_mem_bank" 1 t pre post))
                 (s260-tape-row t pre post)))
  :hints (("Goal" :in-theory (union-theories '(s260-source-access-rows acl2::associativity-of-append
                          acl2::append-when-not-consp s260-append-null-of-list s260-tape-row-is-list (:e consp) (:e binary-append))
                                      (theory 'minimal-theory)))))

(defthmd s260-cache-and-other-banks-have-distinct-observed-widths
  (and (equal (s260-observed-write-width :kc) 16)
       (equal (s260-observed-write-width :vc) 16)
       (implies (not (member-equal bank '(:kc :vc)))
                (equal (s260-observed-write-width bank) (s260-local-write-width bank))))
  :hints (("Goal" :in-theory (enable s260-observed-write-width))))

(defthmd s260-retirement-has-the-sole-expected-write-row-at-the-physical-width
  (b* ((p (list 1 rx))
       (service (mv-nth 1 (s260-service-rise prior p fixed)))
       ((mv & pre post) (s260-instrumented-rise prior p fixed))
       (tx (acl2::m5d-inflight rom s)) (dst (nth 2 tx)) (bank (car dst)) (value (nth 3 tx))
       (age (acl2::tp-get :age s)) (width (s260-observed-write-width bank)))
    (implies (and (bitp rx) (s260-core-matches-running-model prior fixed s rom)
                  (s260-compute-edge-permitted-p service) (not (s260-reference-cancel-p s))
                  (not (mv-nth 2 (acl2::tp-cycle p edge rom s)))
                  (equal age (1- (acl2::tp-slot (car tx))))
                  (s260-completed-result-agrees service tx age)
                  (integerp value))
             (equal (s260-source-access-rows t pre post)
                    (list (list bank dst (logext width value))))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-active-reference-write-selects-a-known-destination-bank
                 s260-nonterminal-running-clock-has-no-tape-write-row
                 (:instance s260-local-write-rows-follow-the-unique-reference-destination
                   (banks *s14-model-banks*))
                 (:instance s260-a-retiring-cache-bank-has-only-one-observed-write-across-its-two-halves (bank :kc))
                 (:instance s260-a-retiring-cache-bank-has-only-one-observed-write-across-its-two-halves (bank :vc))
                 (:instance s260-source-write-rows-group-ordinary-cache-and-tape-accesses
                   (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))
                   (post (mv-nth 2 (s260-instrumented-rise prior (list 1 rx) fixed))))
                 (:instance s260-cache-and-other-banks-have-distinct-observed-widths
                   (bank (car (nth 2 (acl2::m5d-inflight rom s)))))
                 (:instance s260-selected-retirement-destination-width-is-a-physical-width
                   (bank (car (nth 2 (acl2::m5d-inflight rom s)))))
                 (:instance s260-observing-the-encoded-retirement-gives-the-signed-port-value
                   (width (s260-observed-write-width (car (nth 2 (acl2::m5d-inflight rom s)))))
                   (value (nth 3 (acl2::m5d-inflight rom s)))))
           :expand ((:free (bank) (member-equal bank '(:kc :vc)))
                    (:free (bank) (member-equal bank '(:vc)))
                    (:free (bank) (member-equal bank nil)))
           :in-theory (union-theories '(s260-kv-memory-unit binary-append
                         (:e no-duplicatesp-equal) (:e subsetp-equal) (:e strip-cars)
                         (:e bitp) (:e consp) (:e equal) (:e posp) (:e <)
                         car-cons cdr-cons endp atom)
                                      (theory 'minimal-theory)))))

(defthmd s260-nonterminal-writeback-clock-satisfies-v2-when-its-value-fits
  (b* ((p (list 1 rx))
       (service (mv-nth 1 (s260-service-rise prior p fixed)))
       ((mv & pre post) (s260-instrumented-rise prior p fixed))
       ((mv & & commit) (acl2::tp-cycle p edge rom s))
       (tx (acl2::m5d-inflight rom s)) (age (acl2::tp-get :age s))
       (record (mv-nth 0 (s260-observe-source-edge pre post edge ghost))))
    (implies (and (bitp rx) (s260-core-matches-running-model prior fixed s rom)
                  (s260-compute-edge-permitted-p service) (not (s260-reference-cancel-p s))
                  (equal age (1- (acl2::tp-slot (car tx)))) (not commit)
                  (s260-busy-age-state-is-cropped prior)
                  (s260-engine-busy-ports-are-binary prior fixed)
                  (equal (s260-pin "uart_tx" post) 1)
                  (equal (car ghost) (acl2::tp-get :owner s))
                  (s260-completed-result-agrees service tx age)
                  (signed-byte-p (s260-observed-write-width (car (nth 2 tx))) (nth 3 tx)))
             (acl2::tp-v2-matches (list p) (list record) edge rom s)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-nonterminal-retirement-record-matches-the-reference-if-the-write-row-does
                 s260-retirement-has-the-sole-expected-write-row-at-the-physical-width
                 s260-active-reference-write-selects-a-known-destination-bank
                 (:instance s260-selected-retirement-destination-width-is-a-physical-width
                   (bank (car (nth 2 (acl2::m5d-inflight rom s))))))
           :in-theory (union-theories '(acl2::logext-identity signed-byte-p integer-range-p
                         (:e equal) (:e consp))
                                      (theory 'minimal-theory)))))

; Read the matching retirement record from the first STEP in the trace from reset.

(defthmd s260-a-reached-first-step-scalar-retirement-fits-its-port
  (b* ((rom (s260-trained-tensors))
       (fixed (s260-source-configuration))
       (model (s260-reference-after-pins segment origin rom running))
       (tx (acl2::m5d-inflight rom model)) (bank (car (nth 2 tx))))
    (implies (and (s260-first-run-origin-p history rx powerup launched running origin)
                  (s260-matching-running-prefix-p segment launched fixed origin rom running)
                  (s260-core-matches-running-model (s260-state-after-pins segment launched fixed) fixed model rom)
                  (consp (acl2::tp-get :plan model))
                  (s260-scalar-key-p bank))
             (signed-byte-p (s260-observed-write-width bank) (nth 3 tx))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance stories260k-rtl-all-reached-scalar-reads-and-writes-fit-the-source-registers-exactly
                   (bank (car (nth 2 (acl2::m5d-inflight (s260-trained-tensors)
                                                        (s260-reference-after-pins segment origin (s260-trained-tensors) running)))))
                   (pair nil))
                 (:instance s260-active-scalar-destination-is-a-singleton-key
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (fixed (s260-source-configuration)) (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running))
                   (bank (car (nth 2 (acl2::m5d-inflight (s260-trained-tensors)
                                                        (s260-reference-after-pins segment origin (s260-trained-tensors) running)))))))
           :in-theory (union-theories '(s260-first-run-origin-p s260-matching-running-prefix-p
                         s260-observed-write-width s260-local-write-width s260-scalar-key-p
                         member-equal (:e nth) (:e bitp) (:e equal) (:e consp) car-cons cdr-cons endp atom)
                                      (theory 'minimal-theory)))))

(defthmd s260-first-step-writeback-from-launch-satisfies-v2-when-its-value-fits
  (b* ((rom (s260-trained-tensors))
       (fixed (s260-source-configuration))
       (p (list 1 finish-rx))
       (whole (append segment (list p)))
       (ending (s260-state-after-pins segment launched fixed))
       (model (s260-reference-after-pins segment origin rom running))
       (at (+ origin (len segment)))
       (tx (acl2::m5d-inflight rom model)) (bank (car (nth 2 tx)))
       (ghost (s260-observer-after-pins segment launched fixed origin launch-ghost))
       ((mv & pre post) (s260-instrumented-rise ending p fixed))
       (record (mv-nth 0 (s260-observe-source-edge pre post at ghost))))
    (implies (and (s260-first-run-origin-p history rx powerup launched running origin)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p whole origin rom running)
                  (equal (car launch-ghost) (acl2::tp-get :owner running))
                  (equal (acl2::tp-get :age model) (1- (acl2::tp-slot (car tx))))
                  (not (mv-nth 2 (acl2::tp-cycle p at rom model)))
                  (or (s260-scalar-key-p bank)
                      (signed-byte-p (s260-observed-write-width bank) (nth 3 tx))))
             (acl2::tp-v2-matches (list p) (list record) at rom model)))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-first-run-needs-only-reference-running-inputs
                   (pins (append segment (list (list 1 finish-rx)))))
                 s260-the-first-completion-edge-is-reached-with-matched-computation
                 (:instance s260-first-step-running-uart-contacts-agree-throughout
                   (segment (append segment (list (list 1 finish-rx)))))
                 (:instance s260-the-commit-edge-has-matching-context-after-an-uninterrupted-prefix
                   (prior launched) (edge origin) (fixed (s260-source-configuration))
                   (rom (s260-trained-tensors)) (s running) (ghost launch-ghost))
                 s260-a-reached-first-step-scalar-retirement-fits-its-port
                 s260-first-step-clock-with-idle-reference-has-idle-tx
                 s260-first-step-origin-and-every-later-prefix-have-cropped-busy-and-age
                 s260-all-matching-first-run-prefixes-have-binary-engine-busy-bits
                 (:instance s260-nonterminal-final-age-has-exactly-the-reference-write-effect
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (rx finish-rx) (rom (s260-trained-tensors)) (fixed (s260-source-configuration))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running))
                   (edge (+ origin (len segment))))
                 (:instance s260-nonterminal-writeback-clock-satisfies-v2-when-its-value-fits
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (rx finish-rx) (rom (s260-trained-tensors)) (fixed (s260-source-configuration))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running))
                   (edge (+ origin (len segment)))
                   (ghost (s260-observer-after-pins segment launched (s260-source-configuration) origin launch-ghost))))
           :in-theory (theory 'minimal-theory))))

(defthm stories260k-rtl-first-step-nonterminal-writeback-record-matches-v2-at-its-destination-width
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
                  (or (s260-scalar-key-p bank)
                      (signed-byte-p (s260-observed-write-width bank) (nth 3 tx))))
             (acl2::tp-v2-matches (list p) (list record) edge rom model)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-first-step-launch-establishes-the-owner-of-the-reference-plan
                 s260-observed-commit-record-uses-the-owner-established-by-the-launch
                 (:instance s260-read-the-single-record-after-an-observed-prefix
                   (p (list 1 finish-rx)) (fixed (s260-source-configuration))
                   (prior (mv-nth 0 (s260-instrumented-rise
                                     (s260-state-after-pins history (s260-post-reset-state powerup)
                                                         (s260-source-configuration))
                                     (list 1 rx) (s260-source-configuration))))
                   (edge (1+ (1+ (len history)))) (ghost (list (1+ (len history)) nil)))
                 (:instance s260-first-step-writeback-from-launch-satisfies-v2-when-its-value-fits
                   (launched (mv-nth 0 (s260-instrumented-rise
                                     (s260-state-after-pins history (s260-post-reset-state powerup)
                                                         (s260-source-configuration))
                                     (list 1 rx) (s260-source-configuration))))
                   (running (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors)
                                    (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))
                   (origin (1+ (1+ (len history)))) (launch-ghost (list (1+ (len history)) nil))))
           :in-theory (union-theories '(s260-first-run-origin-p natp (:type-prescription len) (:e integerp)
                                        car-cons cdr-cons)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
