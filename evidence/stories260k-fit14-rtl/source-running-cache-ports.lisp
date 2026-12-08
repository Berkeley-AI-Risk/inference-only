(in-package "SV")

(include-book "source-cache-plane-state" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-running-scratch-ports" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

; Match the two split cache banks' source controls to the logical reads
; and writes of the current reference transaction.

(defund s260-cache-bank-enable-paths (bank)
  (s260-child-paths '("core")
    (list (s260-cache-read-enable-pin bank) (s260-cache-write-enable-pin (s260-kv-memory-unit bank)))))

(defthmd s260-measured-request-pair-denotes-the-cache-enables
  (implies (member-equal bank '(:kc :vc))
    (equal (s260-port-values (s260-cache-bank-enable-paths bank) pre)
           (s260-selected-request-pair bank *s14-model-banks*
                                      (s260-port-values (s260-access-outputs) pre))))
  :hints (("Goal" :cases ((eq bank :kc))
           :in-theory (union-theories
             '(s260-cache-bank-enable-paths s260-cache-read-enable-pin s260-cache-write-enable-pin
               s260-kv-memory-unit s260-child-paths s260-selected-request-pair s260-port-values
               (:e s260-access-outputs) member-equal eq atom endp binary-append
               (:e binary-append) (:e consp) (:e equal) car-cons cdr-cons)
             (theory 'minimal-theory)))))

(defthmd s260-expected-split-cache-bank-request
  (implies (member-equal bank '(:kc :vc))
     (equal (s260-selected-request-pair bank *s14-model-banks* (s260-instruction-bank-strobes ins age store))
            (list (s14-b (and (equal age 0) (s14-uses-bank (cddr ins) bank)))
                  (s14-b (and (equal store 1) (eq bank (caadr ins)))))))
  :hints (("Goal" :cases ((equal bank :kc))
           :in-theory (union-theories
             '(s260-instruction-bank-strobes s260-selected-request-pair-from-instruction
               member-equal eq (:e assoc-equal) (:e atom) (:e equal) (:e consp) car-cons cdr-cons)
             (theory 'minimal-theory)))))

(defthmd s260-split-cache-enable-paths-are-sampled-by-the-service
  (implies (member-equal bank '(:kc :vc))
           (s260-projected-paths-known-p (s260-cache-bank-enable-paths bank) (cadr (s260-machine))))
  :hints (("Goal" :cases ((equal bank :kc))
           :in-theory (union-theories
              '(member-equal eq (:e s260-cache-bank-enable-paths) (:e s260-machine)
                (:e s260-projected-paths-known-p) (:e car) (:e cdr) (:e atom))
              (theory 'minimal-theory)))))

(defthmd s260-sampled-cache-enables-from-the-running-instruction
  (b* ((pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed)))
       (measured (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))
       (ins (s260-current-reference-instruction s)) (age (acl2::tp-get :age s)) (op (car ins)))
    (implies (and (bitp rx) (member-equal bank '(:kc :vc))
                  (s260-core-matches-running-model prior fixed s rom) (s260-compute-edge-permitted-p pre))
             (equal (s260-port-values (s260-cache-bank-enable-paths bank) measured)
                    (list (s14-b (and (equal age 0) (s14-uses-bank (cddr ins) bank)))
                          (s14-b (and (equal age (1- (acl2::tp-slot op))) (eq bank (caadr ins))))))))
  :hints (("Goal" :use
            (s260-physical-request-ports-match-the-live-model
             s260-split-cache-enable-paths-are-sampled-by-the-service
             (:instance s260-original-groups-on-both-edges
              (paths (s260-cache-bank-enable-paths bank)) (pins (list 1 rx)))
             (:instance s260-measured-strobe-equality-determines-bank-flags
              (pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))))
             (:instance s260-measured-request-pair-denotes-the-cache-enables
              (pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed)))))
           :in-theory (union-theories '(s260-expected-split-cache-bank-request eq (:e equal))
                                     (theory 'minimal-theory)))))

(defund s260-cache-bank-address-paths (bank)
  (s260-child-paths '("core")
    (list (s260-cache-read-address-pin bank) (s260-kv-field (s260-kv-memory-unit bank) t))))

(defthmd s260-cache-core-addresses-are-the-sampled-addresses
  (implies (member-equal bank '(:kc :vc))
           (equal (s260-port-values (s260-cache-bank-address-paths bank) pre)
                  (cdr (assoc-equal bank (s260-sampled-bank-addresses pre)))))
  :hints (("Goal" :cases ((eq bank :kc))
           :in-theory (union-theories
             '(s260-sampled-bank-addresses s260-bind-addresses s260-port-values
               s260-cache-bank-address-paths s260-cache-read-address-pin s260-kv-field
               s260-kv-memory-unit s260-child-paths (:e s260-address-output-paths)
               s260-run-nth-cons nthcdr take acons endp atom assoc-equal member-equal eq
               (:e zp) (:e binary-+) (:e car) (:e cdr) (:e equal) (:e binary-append)
               (:e consp) (:e assoc-equal) (:e take) (:e nthcdr) car-cons cdr-cons)
             (theory 'minimal-theory)))))

(defthmd s260-a-cache-address-is-its-own-read-bank
  (implies (member-equal bank '(:kc :vc))
           (equal (equal (s14-read-bank addr) bank) (equal (car addr) bank)))
  :hints (("Goal" :in-theory (enable s14-read-bank member-equal))))

(defthmd s260-current-cache-argument-is-found-in-the-direct-reference-reads
  (implies (member-equal bank '(:kc :vc))
           (iff (s260-first-ordinary-read bank (strip-cars (acl2::tp-args args idx ram rom tape)))
                (s14-uses-bank args bank)))
  :hints (("Goal" :induct (len args)
           :in-theory (union-theories
             '(len s260-first-ordinary-read s14-uses-bank s260-a-cache-address-is-its-own-read-bank
               s260-destination-address-bank-survives-resolution acl2::tp-args strip-cars atom eq endp
               acl2::tp-address (:e car) (:e cdr) (:e strip-cars) (:e consp) car-cons cdr-cons)
             (theory 'minimal-theory)))))

(defthmd s260-cache-transaction-read-and-write-banks
  (b* ((tx (acl2::m5d-inflight rom s)) (ins (s260-current-reference-instruction s)))
    (implies (and (bitp rx) (member-equal bank '(:kc :vc))
                  (s260-core-matches-running-model prior fixed s rom))
             (and (iff (s260-first-ordinary-read bank (s260-direct-read-addresses tx))
                       (s14-uses-bank (cddr ins) bank))
                  (equal (car (nth 2 tx)) (caadr ins)) (equal (car tx) (car ins)))))
  :hints (("Goal" :do-not '(preprocess) :use
            (stories260k-rtl-all-104-source-sites-select-the-current-model-transaction-and-drive-its-opcode
             (:instance s260-current-reference-instruction-is-the-source-site (q (s260-saved-cursor prior fixed)))
             (:instance s260-model-transaction-names-its-instruction-op
              (pc (nth 2 (s260-saved-cursor prior fixed))) (i (nth 4 (s260-saved-cursor prior fixed)))
              (j (nth 5 (s260-saved-cursor prior fixed))) (k (nth 6 (s260-saved-cursor prior fixed)))
              (ell (nth 7 (s260-saved-cursor prior fixed))) (pos (nth 8 (s260-saved-cursor prior fixed)))
              (ram (acl2::tp-get :ram s)) (tape (acl2::tp-get :tape s)))
             (:instance s260-running-transaction-original-read-list (q (s260-saved-cursor prior fixed))
              (ram (acl2::tp-get :ram s)) (tape (acl2::tp-get :tape s)))
             (:instance s260-explicit-args-and-final-address-of-transaction (q (s260-saved-cursor prior fixed))
              (ram (acl2::tp-get :ram s)) (tape (acl2::tp-get :tape s))))
           :in-theory (union-theories '(s260-core-matches-running-model s260-site-transaction-for-cursor
               s260-site-explicit-arguments s260-destination-address-bank-survives-resolution
               s260-current-cache-argument-is-found-in-the-direct-reference-reads)
             (theory 'minimal-theory)))))

(defthmd s260-cache-bank-address-kind
  (implies (and (member-equal bank '(:kc :vc)) (equal (car addr) bank))
           (and (equal (s14-read-bank addr) bank)
                (equal (s260-flat-read-port addr) (s14-flat-address addr))
                (assoc-equal bank *s260-address-shape*)
                (assoc-equal bank *s14-bank-address-ports*)))
  :hints (("Goal" :in-theory (enable s260-flat-read-port s14-read-bank member-equal))))

(defthmd stories260k-rtl-cache-requests-and-addresses-follow-the-running-reference-transaction
  (b* ((pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed)))
       (measured (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))
       (tx (acl2::m5d-inflight rom s)) (age (acl2::tp-get :age s))
       (rd (s260-first-ordinary-read bank (s260-direct-read-addresses tx))) (dst (nth 2 tx))
       ((list re we) (s260-port-values (s260-cache-bank-enable-paths bank) measured))
       ((list ra wa) (s260-port-values (s260-cache-bank-address-paths bank) measured)))
    (implies (and (bitp rx) (member-equal bank '(:kc :vc))
                  (s260-core-matches-running-model prior fixed s rom) (s260-compute-edge-permitted-p pre))
             (and (equal re (s14-b (and (equal age 0) rd)))
                  (equal we (s14-b (and (equal age (1- (acl2::tp-slot (car tx)))) (eq bank (car dst)))))
                  (implies rd (equal ra (s14-flat-address rd)))
                  (implies (equal bank (car dst)) (equal wa (s14-flat-address dst))))))
  :hints (("Goal" :do-not '(preprocess) :use
            (s260-sampled-cache-enables-from-the-running-instruction s260-cache-transaction-read-and-write-banks
             stories260k-rtl-the-physical-array-write-address-is-the-destination-of-the-running-reference-transaction
             (:instance s260-cache-core-addresses-are-the-sampled-addresses
              (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))
             (:instance s260-first-selected-read-is-a-member (addresses (s260-direct-read-addresses (acl2::m5d-inflight rom s))))
             (:instance s260-cache-bank-address-kind (addr (nth 2 (acl2::m5d-inflight rom s))))
             (:instance s260-cache-bank-address-kind
              (addr (s260-first-ordinary-read bank (s260-direct-read-addresses (acl2::m5d-inflight rom s)))))
             (:instance stories260k-rtl-every-direct-array-read-port-addresses-the-operand-of-the-running-reference-transaction
              (addr (s260-first-ordinary-read bank (s260-direct-read-addresses (acl2::m5d-inflight rom s))))))
           :in-theory (union-theories '(eq s14-b car-cons cdr-cons cons-equal (:e equal))
                                     (theory 'minimal-theory)))))

(defund s260-cache-address-p (addr)
  (and (true-listp addr) (equal (len addr) 4) (member-equal (car addr) '(:kc :vc))
       (unsigned-byte-p 3 (nth 1 addr)) (< (nth 1 addr) 5)
       (unsigned-byte-p 7 (nth 2 addr)) (unsigned-byte-p 5 (nth 3 addr))))

(defthmd s260-in-range-cache-address-fits-the-physical-address-pins
  (implies (s260-cache-address-p addr) (unsigned-byte-p 15 (s14-flat-address addr)))
  :hints (("Goal" :in-theory (enable s260-cache-address-p s14-flat-address unsigned-byte-p integer-range-p))))

(defun s260-cache-operands-in-range (args idx)
  (if (atom args) t
    (and (implies (member-equal (caar args) '(:kc :vc))
                  (s260-cache-address-p (acl2::tp-address (car args) idx)))
         (s260-cache-operands-in-range (cdr args) idx))))

(defund s260-site-cache-addresses-in-range (pc i j k ell pos)
  (s260-cache-operands-in-range (cdr (s260-address-instruction pc))
                               (s260-reference-index-env i j k ell pos)))

(defun s260-cache-template-uses-a-bank-p (args)
  (if (atom args) nil
    (or (member-equal (caar args) '(:kc :vc))
        (s260-cache-template-uses-a-bank-p (cdr args)))))

(defthmd s260-template-with-no-cache-bank-has-no-cache-address-obligation
  (implies (not (s260-cache-template-uses-a-bank-p args))
           (s260-cache-operands-in-range args idx))
  :hints (("Goal" :induct (s260-cache-template-uses-a-bank-p args)
           :in-theory (e/d (s260-cache-operands-in-range) (s260-cache-address-p acl2::tp-address)))))

(defun s260-cache-site-coverage-p (n)
  (if (zp n) t
    (and (equal (if (s260-cache-template-uses-a-bank-p (cdr (s260-address-instruction (1- n)))) t nil)
                (if (member-equal (1- n) '(38 39 43 51)) t nil))
         (s260-cache-site-coverage-p (1- n)))))

(defthmd s260-only-four-source-sites-access-the-key-value-cache
  (s260-cache-site-coverage-p 104)
  :hints (("Goal" :in-theory (union-theories '((:e s260-cache-site-coverage-p)) (theory 'minimal-theory)))))

(defthmd s260-cache-site-coverage-at-pc
  (implies (and (natp pc) (< pc (nfix n)) (s260-cache-site-coverage-p n))
           (iff (s260-cache-template-uses-a-bank-p (cdr (s260-address-instruction pc)))
                (member-equal pc '(38 39 43 51))))
  :hints (("Goal" :induct (s260-cache-site-coverage-p n)
           :in-theory (e/d (s260-cache-site-coverage-p) (s260-address-instruction s260-cache-template-uses-a-bank-p)))))

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defun s260-cache-geometry-events (sites)
  (if (atom sites) nil
    (let* ((pc (car sites))
           (name (acl2::packn-pos (list 's260-cache-geometry-at- pc) 's260-cache-address-p)))
      (cons `(local (fgl::def-fgl-thm ,name
                (implies (s14-in-address-domain ,pc i j k ell pos 0 0)
                         (s260-site-cache-addresses-in-range ,pc i j k ell pos))
                :rule-classes nil))
            (s260-cache-geometry-events (cdr sites))))))

(make-event (cons 'progn (s260-cache-geometry-events '(38 39 43 51))))

(defthmd s260-cache-addresses-in-the-source-program-are-in-range
  (implies (and (natp pc) (< pc 104) (s14-in-address-domain pc i j k ell pos 0 0))
           (s260-site-cache-addresses-in-range pc i j k ell pos))
  :hints (("Goal" :cases ((equal pc 38) (equal pc 39) (equal pc 43) (equal pc 51))
           :use (s260-only-four-source-sites-access-the-key-value-cache
                 s260-cache-geometry-at-38 s260-cache-geometry-at-39
                 s260-cache-geometry-at-43 s260-cache-geometry-at-51
                 (:instance s260-cache-site-coverage-at-pc (n 104))
                 (:instance s260-template-with-no-cache-bank-has-no-cache-address-obligation
                  (args (cdr (s260-address-instruction pc)))
                  (idx (s260-reference-index-env i j k ell pos))))
           :in-theory (union-theories
             '(s260-site-cache-addresses-in-range member-equal (:e consp) (:e equal)
               (:e natp) (:e nfix) car-cons cdr-cons)
             (theory 'minimal-theory)))))

(defthmd s260-in-range-cache-arguments-cover-a-resolved-key
  (implies (and (s260-cache-operands-in-range args idx)
                (member-equal addr (strip-cars (acl2::tp-args args idx ram rom tape)))
                (member-equal (car addr) '(:kc :vc)))
           (s260-cache-address-p addr))
  :hints (("Goal" :induct (len args)
           :in-theory (union-theories
            '(len s260-cache-operands-in-range acl2::tp-args s260-destination-address-bank-survives-resolution
              strip-cars member-equal atom endp (:e consp) (:e car) (:e cdr) (:e strip-cars)
              (:e member-equal) car-cons cdr-cons)
            (theory 'minimal-theory)))))

(defthmd s260-in-range-cache-arguments-cover-destination-and-rest
  (implies (s260-cache-operands-in-range args idx)
           (and (s260-cache-operands-in-range (cdr args) idx)
                (implies (member-equal (caar args) '(:kc :vc))
                         (s260-cache-address-p (acl2::tp-address (car args) idx)))))
  :hints (("Goal" :cases ((consp args))
           :expand ((s260-cache-operands-in-range args idx))
           :in-theory (disable s260-cache-address-p acl2::tp-address))))

(defthmd s260-resolved-cache-sites-have-in-range-logical-keys
  (b* ((ins (s260-address-instruction (nth 2 q)))
       (idx (s260-reference-index-env (nth 4 q) (nth 5 q) (nth 6 q) (nth 7 q) (nth 8 q)))
       (dst (acl2::tp-address (cadr ins) idx)))
    (implies (s14-progress-domain q)
             (and (implies (member-equal (car dst) '(:kc :vc)) (s260-cache-address-p dst))
                  (implies (and (member-equal addr (strip-cars (s260-site-explicit-arguments q ram rom tape)))
                                (member-equal (car addr) '(:kc :vc)))
                           (s260-cache-address-p addr)))))
  :hints (("Goal" :use
            ((:instance s260-running-register-limits-for-bank-strobes (q q))
             (:instance s260-running-counters-satisfy-the-address-domain (token 0) (arg0 0))
             (:instance s260-cache-addresses-in-the-source-program-are-in-range
              (pc (nth 2 q)) (i (nth 4 q)) (j (nth 5 q)) (k (nth 6 q)) (ell (nth 7 q)) (pos (nth 8 q)))
             (:instance s260-in-range-cache-arguments-cover-destination-and-rest
              (args (cdr (s260-address-instruction (nth 2 q))))
              (idx (s260-reference-index-env (nth 4 q) (nth 5 q) (nth 6 q) (nth 7 q) (nth 8 q))))
             (:instance s260-in-range-cache-arguments-cover-a-resolved-key
              (args (cddr (s260-address-instruction (nth 2 q))))
              (idx (s260-reference-index-env (nth 4 q) (nth 5 q) (nth 6 q) (nth 7 q) (nth 8 q)))))
           :in-theory (union-theories '(s260-site-explicit-arguments s260-site-cache-addresses-in-range
              s260-destination-address-bank-survives-resolution (:e unsigned-byte-p) (:e member-equal)
              (:e strip-cars) (:e car) (:e cdr) atom endp acl2::tp-args)
             (theory 'minimal-theory)))))

(defthmd s260-live-reference-cache-keys-are-in-range
  (b* ((tx (acl2::m5d-inflight rom s)) (dst (nth 2 tx)))
    (implies (and (bitp rx) (s260-core-matches-running-model prior fixed s rom))
             (and (implies (member-equal (car dst) '(:kc :vc)) (s260-cache-address-p dst))
                  (implies (and (member-equal addr (s260-direct-read-addresses tx))
                                (member-equal (car addr) '(:kc :vc)))
                           (s260-cache-address-p addr)))))
  :hints (("Goal" :do-not '(preprocess) :use
            (stories260k-rtl-all-104-source-sites-select-the-current-model-transaction-and-drive-its-opcode
             (:instance s260-running-transaction-original-read-list (q (s260-saved-cursor prior fixed))
              (ram (acl2::tp-get :ram s)) (tape (acl2::tp-get :tape s)))
             (:instance s260-explicit-args-and-final-address-of-transaction (q (s260-saved-cursor prior fixed))
              (ram (acl2::tp-get :ram s)) (tape (acl2::tp-get :tape s)))
             (:instance s260-resolved-cache-sites-have-in-range-logical-keys (q (s260-saved-cursor prior fixed))
              (ram (acl2::tp-get :ram s)) (tape (acl2::tp-get :tape s))))
           :in-theory (union-theories '(s260-core-matches-running-model s260-site-transaction-for-cursor)
                                     (theory 'minimal-theory)))))

(defthmd stories260k-rtl-running-reference-keeps-the-cache-plane-controls-in-range
  (b* ((pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed)))
       (measured (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))
       (prefix (s260-plane-path (s260-kv-memory-unit bank) half plane)))
    (implies (and (bitp rx) (member-equal bank '(:kc :vc)) (bitp half)
                  (s260-core-matches-running-model prior fixed s rom) (s260-compute-edge-permitted-p pre))
             (s260-plane-bank-controls-in-range prefix measured)))
  :hints (("Goal" :cases ((eq bank :kc)) :do-not '(preprocess) :use
            (stories260k-rtl-cache-requests-and-addresses-follow-the-running-reference-transaction
             (:instance s260-first-selected-read-is-a-member (addresses (s260-direct-read-addresses (acl2::m5d-inflight rom s))))
             (:instance s260-live-reference-cache-keys-are-in-range
              (addr (s260-first-ordinary-read bank (s260-direct-read-addresses (acl2::m5d-inflight rom s)))))
             (:instance s260-in-range-cache-address-fits-the-physical-address-pins
              (addr (s260-first-ordinary-read bank (s260-direct-read-addresses (acl2::m5d-inflight rom s)))))
             (:instance s260-in-range-cache-address-fits-the-physical-address-pins (addr (nth 2 (acl2::m5d-inflight rom s)))))
           :in-theory (union-theories
             '(s260-plane-bank-controls-in-range s260-plane-path s260-cache-plane-gate-inputs
               s260-kv-memory-unit s260-cache-bank-enable-paths s260-cache-bank-address-paths
               s260-cache-read-enable-pin s260-cache-write-enable-pin s260-cache-read-address-pin s260-kv-field
               s260-child-paths s260-port-values s14-b member-equal eq atom endp
               (:e atom) (:e bitp) (:e consp) (:e equal) (:e append) (:e cons) car-cons cdr-cons cons-equal)
             (theory 'minimal-theory)))))
