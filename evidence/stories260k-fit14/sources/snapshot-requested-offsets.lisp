(in-package "SV")
(include-book "snapshot-m1-addresses" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "snapshot-m1-strobes" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "observer-fetch-values" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (include-book "std/lists/nth" :dir :system))
; This view preserves exactly the pin lists and widths. Removing the architectural
; base and choosing the offset tag makes the common decoder return a raw bank-local
; number even for scalars, whose normal observer representation omits that number.
(defun s14-snapshot-offset-view-row (lane) (list* :offset 0 (cddr lane)))
(defun s14-snapshot-offset-view (lanes)
 (if (endp lanes) nil (cons (s14-snapshot-offset-view-row (car lanes)) (s14-snapshot-offset-view (cdr lanes)))))
(defun s14-snapshot-extract-raw-offset (addr)
 (if (eq (car addr) :offset) (cadr addr) :unobserved))
(defun s14-snapshot-predicted-local-offset (n write lanes packed)
 (let ((addr (s14-snapshot-decode-selected-address n write (s14-snapshot-offset-view lanes) packed)))
   (s14-snapshot-extract-raw-offset addr)))
(local (defthm s14-snapshot-offset-view-is-wire-preserving
 (and (equal (len (s14-snapshot-offset-view lanes)) (len lanes))
      (equal (s14-snapshot-layout-address-wires (s14-snapshot-offset-view lanes)) (s14-snapshot-layout-address-wires lanes)))
 :hints (("Goal" :induct (len lanes) :in-theory (enable s14-snapshot-layout-address-wires s14-snapshot-offset-view-row)))))
(local (defthm s14-snapshot-selected-offset-view-row
 (implies (and (natp n) (< n (len lanes)))
   (equal (nth n (s14-snapshot-offset-view lanes)) (s14-snapshot-offset-view-row (nth n lanes))))
 :hints (("Goal" :induct (s14-snapshot-row-index-induction n lanes) :in-theory (enable nth s14-snapshot-offset-view)))))
(local (defthm s14-snapshot-any-offset-word-is-natural-or-unknown
 (implies (not (natp (s14-probe-word names pre))) (equal (s14-probe-word names pre) :unobserved))
 :hints (("Goal" :induct (len names) :in-theory (e/d (s14-probe-word bitp) (s14-probe-bit))))))
(local (defthm s14-snapshot-offset-view-keeps-raw-number
 (equal (let ((out (s14-lane-address (s14-snapshot-offset-view-row lane) write pre)))
          (s14-snapshot-extract-raw-offset out))
        (s14-probe-word (nth (if write 5 4) lane) pre))
 :hints (("Goal" :cases (write (natp (s14-probe-word (nth (if write 5 4) lane) pre)))
        :in-theory (e/d (s14-snapshot-offset-view-row s14-lane-address s14-probe-address s14-snapshot-extract-raw-offset)
                         (s14-probe-word))))))
(defthmd s14-snapshot-all-47-raw-address-words-are-board-input-functions
 (let* ((lanes (s14-native-strobe-catalog)) (pre (mv-nth 1 (s14-native-half-clock prior 0 rst rx nil)))
        (env (s14-snapshot-state-env prior rst rx)))
  (implies (and (natp n) (< n (len lanes)) (s14-snapshot-byte-sources-p env (s14-snapshot-address-quality-types)))
   (equal (s14-probe-word (nth (if write 5 4) (nth n lanes)) pre)
          (s14-snapshot-predicted-local-offset n write lanes (svex-eval (s14-snapshot-predicted-address-word) env)))))
 :hints (("Goal" :use (s14-all-555-native-clocked-address-pins-match-independent-regional-address-generation
       (:instance s14-snapshot-offset-view-keeps-raw-number (lane (nth n (s14-native-strobe-catalog)))
            (pre (mv-nth 1 (s14-native-half-clock prior 0 rst rx nil))))
       (:instance s14-snapshot-decoded-port-selects-the-original-lane-address (rows (s14-snapshot-offset-view (s14-native-strobe-catalog)))
            (pre (mv-nth 1 (s14-native-half-clock prior 0 rst rx nil))) (tail 0)))
      :in-theory (union-theories '(s14-snapshot-predicted-local-offset s14-snapshot-original-address-contacts
           s14-snapshot-offset-view-is-wire-preserving s14-snapshot-selected-offset-view-row)
                                (theory 'minimal-theory)) :do-not-induct t)))

; The expected physical row selection uses only the independently computed
; strobe mask. No observed address, payload, or write-enable is read from an event.
(defun s14-snapshot-read-selectors (lanes idx mask)
 (if (endp lanes) nil
  (let ((rest (s14-snapshot-read-selectors (cdr lanes) (1+ (nfix idx)) (logtail 2 mask))))
    (if (logbitp 0 mask) (cons (list (caar lanes) idx) rest) rest))))
(defun s14-snapshot-row-selectors (rows)
 (if (endp rows) nil (cons (list (caar rows) (cadar rows)) (s14-snapshot-row-selectors (cdr rows)))))
(local (defthm s14-snapshot-mask-selects-exactly-the-captured-read-ports
 (equal (s14-snapshot-row-selectors (s14-captured-reads-at-mask lanes idx mask pre post))
        (s14-snapshot-read-selectors lanes idx mask))
 :hints (("Goal" :induct (s14-captured-reads-at-mask lanes idx mask pre post)
         :in-theory (disable s14-lane-address s14-lane-word logtail logbitp)))))
(local (defthm s14-snapshot-selected-read-bank-has-the-physical-index
 (implies (alistp rows)
   (equal (assoc-equal bank (s14-snapshot-row-selectors rows))
          (let ((row (assoc-equal bank rows))) (and row (list (car row) (cadr row))))))
 :hints (("Goal" :induct (len rows)))))
(defun s14-snapshot-predicted-request-matches-p (arg wanted selectors lanes packed)
 (let* ((addr (car arg)) (bank (s14-reference-arg-family arg)) (row (assoc-eq bank selectors))
        (n (cadr row)) (lane (and row (nth n lanes)))
        (raw (s14-snapshot-predicted-local-offset (nfix n) nil lanes packed)))
  (or (eq bank :immediate) (not (member-eq bank wanted))
      (and row lane (natp (s14-flat-address addr)) (eq (car lane) bank)
           (equal raw (- (s14-flat-address addr) (nfix (nth 1 lane))))
           (natp raw) (s14-runtime-address-matches bank (s14-flat-address addr) addr)))))
(defun s14-snapshot-all-predicted-requests-match (args wanted selectors lanes packed)
 (if (endp args) t
   (and (s14-snapshot-predicted-request-matches-p (car args) wanted selectors lanes packed)
        (s14-snapshot-all-predicted-requests-match (cdr args) wanted selectors lanes packed))))
(local (defthm s14-snapshot-raw-offset-at-present-native-row
 (let* ((lanes (s14-native-strobe-catalog)) (pre (mv-nth 1 (s14-native-half-clock prior 0 rst rx nil)))
        (env (s14-snapshot-state-env prior rst rx)))
  (implies (and (nth n lanes) (s14-snapshot-byte-sources-p env (s14-snapshot-address-quality-types)))
   (equal (s14-snapshot-predicted-local-offset (nfix n) nil lanes (svex-eval (s14-snapshot-predicted-address-word) env))
          (s14-probe-word (nth 4 (nth n lanes)) pre))))
 :hints (("Goal" :use ((:instance s14-snapshot-all-47-raw-address-words-are-board-input-functions (n (nfix n)) (write nil))
                        (:instance acl2::nth-when-too-large (acl2::n n) (acl2::x (s14-native-strobe-catalog))))
    :in-theory (union-theories '(acl2::nth-of-nfix (:type-prescription nfix) natp) (theory 'minimal-theory))))))
(defthmd s14-snapshot-requested-physical-offset-check-only-uses-prior-state
 (let* ((lanes (s14-native-strobe-catalog)) (env (s14-snapshot-state-env prior rst rx))
        (pre (mv-nth 1 (s14-native-half-clock prior 0 rst rx nil))))
   (implies (and (alistp rows) (s14-snapshot-byte-sources-p env (s14-snapshot-address-quality-types)))
     (equal (s14-requested-physical-offsets-match args wanted rows lanes pre)
            (s14-snapshot-all-predicted-requests-match args wanted (s14-snapshot-row-selectors rows) lanes
                                                       (svex-eval (s14-snapshot-predicted-address-word) env)))))
 :hints (("Goal" :induct (len args)
       :in-theory (union-theories '(s14-requested-physical-offsets-match s14-snapshot-all-predicted-requests-match
          s14-snapshot-predicted-request-matches-p s14-snapshot-selected-read-bank-has-the-physical-index
          s14-snapshot-raw-offset-at-present-native-row first car-cons cdr-cons endp (:induction len) (:type-prescription s14-probe-word) (:type-prescription nfix) natp)
                                      (theory 'minimal-theory)))))

(local (defthm s14-snapshot-public-strobe-mask-is-integer
 (integerp (s14-snapshot-public-numeric-mask p))
 :hints (("Goal" :in-theory (e/d (s14-snapshot-public-numeric-mask s14-all-native-storage-row-strobes)
                                    (s14-core-word-row-enables s14-tape-native-pins s14-public-tape-enable-pair logapp))))
 :rule-classes :type-prescription))
(local (defthm s14-snapshot-integer-observed-mask-is-natural
 (implies (integerp (s14-sampled-storage-strobes lanes pre)) (natp (s14-sampled-storage-strobes lanes pre)))
 :hints (("Goal" :induct (len lanes) :in-theory (e/d (s14-sampled-storage-strobes natp bitp)
                                                      (logapp s14-probe-bit))))))
(defthmd s14-native-address-offset-validation-requires-no-observed-output-premise
 (let* ((lanes (s14-native-strobe-catalog)) (env (s14-snapshot-state-env prior rst rx))
        (fields (s14-snapshot-board-fields env)) (mask (s14-snapshot-public-numeric-mask fields))
        (packed (svex-eval (s14-snapshot-predicted-address-word) env))
        (pre (mv-nth 1 (s14-native-half-clock prior 0 rst rx nil))))
  (implies (and (svex-env-boolmasks-ok env (s14-snapshot-required-protocol-inputs))
                (s14-snapshot-legal-public-fields fields)
                (s14-snapshot-byte-sources-p env (s14-snapshot-address-quality-types)))
    (equal (s14-requested-physical-offsets-match args wanted (s14-active-physical-rows lanes 0 nil pre post) lanes pre)
           (s14-snapshot-all-predicted-requests-match args wanted (s14-snapshot-read-selectors lanes 0 mask) lanes packed))))
 :hints (("Goal" :use (s14-every-legal-94-bit-half-clock-sample-is-the-original-m1-regional-function
     (:instance s14-captured-read-rows-are-exactly-the-sampled-port-read-events (lanes (s14-native-strobe-catalog))
           (pre (mv-nth 1 (s14-native-half-clock prior 0 rst rx nil))) (idx 0))
     (:instance s14-snapshot-integer-observed-mask-is-natural (lanes (s14-native-strobe-catalog))
           (pre (mv-nth 1 (s14-native-half-clock prior 0 rst rx nil))))
     (:instance s14-snapshot-requested-physical-offset-check-only-uses-prior-state
           (rows (s14-captured-reads-at-mask (s14-native-strobe-catalog) 0
                     (s14-snapshot-public-numeric-mask (s14-snapshot-board-fields (s14-snapshot-state-env prior rst rx)))
                     (mv-nth 1 (s14-native-half-clock prior 0 rst rx nil)) post))))
  :in-theory (union-theories '(s14-real-samples-form-a-record-list s14-snapshot-mask-selects-exactly-the-captured-read-ports
            (:type-prescription s14-snapshot-public-strobe-mask-is-integer)) (theory 'minimal-theory)) :do-not-induct t)))

