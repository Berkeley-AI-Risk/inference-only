; Bind the checked tape store and snapshot to the independently decoded packet.
(in-package "SV")
(include-book "fitted-trained-tape-physical-write" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (defthmd ts-kpage-eval-bitand
 (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))



(local (defthmd ts-kpage-select-true
 (implies (equal (svex-eval en env) 1) (equal (svex-eval (ts-qd-selected en term) env) (svex-eval term env)))
 :hints (("Goal" :in-theory (union-theories '(ts-qd-selected ts-probability-true-guard-selects-the-expression) (theory 'minimal-theory))))))



(defun ts-tape-response-is (code)
 (svex-call 'bitand
   (list (ts-packet-model-connected-equation 0)
         (svex-call '=== (list (ts-packet-model-connected-equation 9) code)))))
(defun ts-tape-decoder-writes-form ()
 (svex-call 'bitor (list (ts-tape-response-is #x80) (ts-tape-response-is #x81))))
(defun ts-tape-decoder-write-check (actual)
 (ts-packet-model-clock-guard
    (if actual (ts-lpos-tape-write-contact) (ts-tape-decoder-writes-form))))
(ts-factor-compare (ts-tape-decoder-write-check t) (ts-tape-decoder-write-check nil)
                   ts-tape-the-parser-asserts-a-write-exactly-on-append-or-sample)

(defun ts-tape-decoded-append-payload ()
 (svex-call 'concat (list 8 (ts-settings-port 8 "low_byte") (s14-public-limit-term 1 (ts-settings-port 8 "high_byte")))))
(defun ts-tape-decoder-append-check (actual)
 (ts-packet-model-clock-guard
     (ts-qd-selected (ts-tape-response-is #x80)
         (if actual (ts-cdf-tape-payload) (ts-tape-decoded-append-payload)))))
(ts-factor-compare (ts-tape-decoder-append-check t) (ts-tape-decoder-append-check nil)
                   ts-tape-the-parser-supplies-exactly-the-decoded-append-token)

(local (defthmd ts-kpage-eval-bitor
 (equal (svex-eval (svex-call 'bitor (list a b)) env) (4vec-bitor (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitor))))))

(local (defthmd ts-tape-response-codes-are-numerical-pairs
 (let ((reply (svexlist-eval (ts-link-reply-terms) env)))
  (implies (and (integerp code) (bitp (car reply)))
   (equal (svex-eval (ts-tape-response-is code) env)
          (if (and (equal (car reply) 1) (equal (cadr reply) code)) 1 0))))
 :hints (("Goal" :in-theory (union-theories '(ts-tape-response-is ts-link-reply-terms ts-head-clock-eval-constant-test
       ts-kpage-eval-bitand svexlist-eval bitp car-cons cdr-cons
       (:e car) (:e cdr) (:e consp) (:e endp) (:e 4vec-bitand) (:e equal)) (theory 'minimal-theory))
         :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-tape-the-unguarded-write-decision-is-the-response
 (let ((reply (svexlist-eval (ts-link-reply-terms) env)))
 (implies (and (ts-parser-registers-defined-p nil env) (ts-parser-interface-defined-p env)
               (bitp (car reply)))
   (equal (svex-eval (ts-lpos-tape-write-contact) env)
       (if (and (equal (car reply) 1) (member-equal (cadr reply) '(#x80 #x81))) 1 0))))
 :hints (("Goal" :use (ts-tape-the-parser-asserts-a-write-exactly-on-append-or-sample)
 :in-theory (union-theories '(ts-tape-decoder-write-check ts-packet-model-typed-fields-enable-the-circuit-check
      ts-tape-response-codes-are-numerical-pairs ts-tape-decoder-writes-form ts-kpage-eval-bitor
      member-equal endp car-cons cdr-cons (:e consp) (:e car) (:e cdr) (:e endp) (:e 4vec-bitor) (:e equal))
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-tape-the-independent-decoder-selects-each-fitted-tape-write
 (let* ((env (ts-row-edge-env rst rx prior)) (receiver (s14-fitted-receiver-view prior))
        (regs (ts-packet-model-state nil env))
        (reply (ts-link-packet-reply (ts-packet-control-row rst rx env) (nth 6 (s14-rx-decode receiver)) regs)))
 (implies (and (bitp rst) (s14-rxp receiver) (ts-parser-registers-defined-p nil env)
                (ts-parser-interface-defined-p env))
    (equal (svex-eval (ts-lpos-tape-write-contact) env)
           (if (and (equal (car reply) 1) (member-equal (cadr reply) '(#x80 #x81))) 1 0))))
 :hints (("Goal" :use (ts-link-decoded-reply-fields-come-from-the-independent-packet-parser
          (:instance ts-tape-the-unguarded-write-decision-is-the-response (env (ts-row-edge-env rst rx prior))))
   :in-theory (union-theories '(ts-link-packet-reply ts-link-reply-pair ts-parser-edge-spec
      nth car-cons cdr-cons member-equal (:e zp) (:e car) (:e cdr) (:e consp) (:e bitp) (:e binary-+) (:e equal))
        (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-tape-the-independent-decoder-supplies-the-fitted-append-word
 (let* ((env (ts-row-edge-env rst rx prior)) (receiver (s14-fitted-receiver-view prior))
        (regs (ts-packet-model-state nil env))
        (reply (ts-link-packet-reply (ts-packet-control-row rst rx env) (nth 6 (s14-rx-decode receiver)) regs)))
 (implies (and (bitp rst) (s14-rxp receiver) (ts-parser-registers-defined-p nil env)
                (ts-parser-interface-defined-p env) (equal reply '(1 #x80)))
   (equal (svex-eval (ts-cdf-tape-payload) env)
          (svex-eval (ts-tape-decoded-append-payload) env))))
 :hints (("Goal" :use (ts-link-decoded-reply-fields-come-from-the-independent-packet-parser
        (:instance ts-tape-the-parser-supplies-exactly-the-decoded-append-token (env (ts-row-edge-env rst rx prior)))
        (:instance ts-tape-response-codes-are-numerical-pairs (env (ts-row-edge-env rst rx prior)) (code #x80)))
   :in-theory (union-theories '(ts-tape-decoder-append-check ts-packet-model-typed-fields-enable-the-circuit-check
          ts-kpage-select-true car-cons cdr-cons (:e car) (:e cdr) (:e bitp) (:e equal))
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-tape-the-empty-tape-needs-no-fitted-memory-initialization
 (ts-lpos-tape-snapshot-p 0 -1 prior nil)
 :hints (("Goal" :in-theory (union-theories '(ts-lpos-tape-snapshot-p unsigned-byte-p integer-range-p
              (:e expt) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not-induct t)))

(defthmd ts-tape-no-fitted-write-retains-the-snapshot
 (implies (and (ts-lpos-tape-snapshot-p 0 (1- (len tape)) prior tape)
               (ts-qn-bits-p pin)
               (equal (svex-eval (ts-lpos-tape-write-contact) (ts-qn-env pin prior)) 0))
   (ts-lpos-tape-snapshot-p 0 (1- (len tape)) (ts-row-state-after prior pin) tape))
 :hints (("Goal" :use (
     (:instance ts-lpos-tape-snapshot-p-necc (start 0) (limit (1- (len tape)))
      (pos (ts-lpos-tape-snapshot-p-witness 0 (1- (len tape)) (ts-row-state-after prior pin) tape)))
     (:instance ts-lpos-each-tape-word-is-unchanged-on-a-fitted-edge-with-no-tape-store
      (pos (ts-lpos-tape-snapshot-p-witness 0 (1- (len tape)) (ts-row-state-after prior pin) tape))))
   :expand ((ts-lpos-tape-snapshot-p 0 (1- (len tape)) (ts-row-state-after prior pin) tape))
   :in-theory (union-theories '((:e equal) (:e <)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-tape-nth-at-or-below-the-appended-slot
 (implies (and (natp pos) (<= pos (len tape)))
    (equal (nth pos (append tape (list word)))
           (if (equal pos (len tape)) word (nth pos tape))))
 :hints (("Goal" :use ((:instance acl2::nth-of-append (n pos) (x tape) (y (list word))))
   :in-theory (union-theories '(natp nth zp acl2::nfix-when-natp fix-of-number acl2::inverse-of-+ acl2::commutativity-of-+
      (:type-prescription len) car-cons cdr-cons (:e nfix) (:e zp) (:e consp) (:e equal))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-tape-a-fitted-write-appends-the-observed-word-to-the-snapshot
 (let* ((env (ts-qn-env pin prior)) (word (svex-eval (ts-cdf-tape-payload) env)) (slot (len tape)))
 (implies (and (ts-lpos-tape-snapshot-p 0 (1- slot) prior tape) (ts-qn-bits-p pin)
               (unsigned-byte-p 8 slot) (unsigned-byte-p 9 word)
               (equal (svex-eval (ts-launch-word 8 "length" nil) env) slot)
               (equal (svex-eval (ts-lpos-tape-write-contact) env) 1))
   (ts-lpos-tape-snapshot-p 0 slot (ts-row-state-after prior pin) (append tape (list word)))))
 :hints (("Goal" :use (
    (:instance ts-lpos-tape-snapshot-p-necc (start 0) (limit (1- (len tape)))
       (pos (ts-lpos-tape-snapshot-p-witness 0 (len tape) (ts-row-state-after prior pin)
                 (append tape (list (svex-eval (ts-cdf-tape-payload) (ts-qn-env pin prior)))))))
    (:instance ts-tape-an-enabled-fitted-store-updates-only-the-current-tape-length
       (pos (ts-lpos-tape-snapshot-p-witness 0 (len tape) (ts-row-state-after prior pin)
                 (append tape (list (svex-eval (ts-cdf-tape-payload) (ts-qn-env pin prior))))))))
  :expand ((:free (data) (ts-lpos-tape-snapshot-p 0 (len tape) (ts-row-state-after prior pin) data)))
  :in-theory (union-theories '(ts-tape-nth-at-or-below-the-appended-slot
     unsigned-byte-p integer-range-p natp (:type-prescription len) (:e expt) (:e <) (:e equal))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
