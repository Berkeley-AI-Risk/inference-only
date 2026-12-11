(in-package "SV")
(include-book "source-sampled-parked-work-gates"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-core-effect-observer"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "std/lists/repeat" :dir :system))
(local (include-book "std/lists/sets" :dir :system))
(local (include-book "std/lists/append" :dir :system))

(defun s03-all-observed-pins-zero-p (paths sample)
  (if (endp paths) t
    (and (equal (s260-pin (car paths) sample) 0)
         (s03-all-observed-pins-zero-p (cdr paths) sample))))

(defthmd s03-zero-observed-pins-are-exactly-the-zero-vector
  (iff (s03-all-observed-pins-zero-p paths sample)
       (equal (s03-measured-paths paths sample) (repeat (len paths) 0)))
  :hints (("Goal" :induct (len paths)
           :in-theory (e/d (s03-all-observed-pins-zero-p s03-measured-paths s260-pin repeat len)
                           (svex-env-lookup)))))

(local (defthm s03-zero-observed-pins-of-an-appended-path-list
  (iff (s03-all-observed-pins-zero-p (append a b) sample)
       (and (s03-all-observed-pins-zero-p a sample) (s03-all-observed-pins-zero-p b sample)))
  :hints (("Goal" :induct (len a)
           :in-theory (enable s03-all-observed-pins-zero-p)))))

(defthmd s03-a-zero-observed-pin-is-zero-at-every-listed-path
  (implies (and (member-equal path paths)
                (s03-all-observed-pins-zero-p paths sample))
    (equal (s260-pin path sample) 0))
  :hints (("Goal" :induct (len paths)
           :in-theory (e/d (s03-all-observed-pins-zero-p member-equal) (s260-pin)))))

(defthmd s03-zero-observed-pins-hold-for-a-subset
  (implies (and (subsetp-equal paths all)
                (s03-all-observed-pins-zero-p all sample))
    (s03-all-observed-pins-zero-p paths sample))
  :hints (("Goal" :induct (len paths)
           :in-theory (e/d (s03-all-observed-pins-zero-p s03-a-zero-observed-pin-is-zero-at-every-listed-path)
                           (s260-pin)))))

(local (defthmd s03-zero-observed-pins-produce-port-values-with-no-nonzero-entry
  (implies (s03-all-observed-pins-zero-p paths pre)
    (equal (remove-equal 0 (s260-port-values paths pre)) nil))
  :hints (("Goal" :induct (len paths)
           :in-theory (e/d (s03-all-observed-pins-zero-p s260-port-values s260-pin remove-equal)
                           (svex-env-lookup))))))

(local (defthmd s03-each-nonempty-observation-group-has-at-least-one-value
  (iff (consp (s260-port-values paths pre)) (consp paths))
  :hints (("Goal" :expand ((s260-port-values paths pre))
           :in-theory (union-theories '(endp (:e consp)) (theory 'minimal-theory))))))

(local (defthmd s03-no-enabled-plane-in-an-all-zero-nonempty-group
  (implies (and (consp paths) (s03-all-observed-pins-zero-p paths pre))
    (equal (s260-common-enable (s260-port-values paths pre)) 0))
  :hints (("Goal"
           :use s03-zero-observed-pins-produce-port-values-with-no-nonzero-entry
           :in-theory (union-theories '(s260-common-enable s03-each-nonempty-observation-group-has-at-least-one-value
                                        (:e equal) (:e consp))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-every-scalar-fetch-has-an-enable-when-its-width-is-positive
  (implies (not (zp bits))
    (consp (s260-scalar-fetch-ports bits operand)))
  :hints (("Goal" :expand ((s260-scalar-fetch-ports bits operand))
           :in-theory (theory 'minimal-theory)))))

(local (defun s03-local-observer-bank-gates (banks writep)
  (if (endp banks) nil
    (b* (((list bank read write stored bits) (car banks))
         (other (s03-local-observer-bank-gates (cdr banks) writep)))
      (cond ((member-eq bank '(:kc :vc)) other)
            ((and stored writep) (cons '("core" . "store") other))
            (stored
             (append (s260-scalar-fetch-ports
                      bits (concatenate 'string (cadr (assoc-eq bank *s14-operand-ports*)) "_bit"))
                     other))
            (t (cons (cons "core" (if writep write read)) other)))))))

(local (defun s03-local-observer-scalar-groups-nonempty-p (banks)
  (if (endp banks) t
    (and (or (not (cadddr (car banks))) (not (zp (nth 4 (car banks)))))
         (s03-local-observer-scalar-groups-nonempty-p (cdr banks))))))

(local (defthmd s03-no-local-memory-event-when-all-its-gates-are-zero
  (implies (and (s03-local-observer-scalar-groups-nonempty-p banks)
                (s03-all-observed-pins-zero-p (s03-local-observer-bank-gates banks writep) pre))
    (equal (s260-local-bank-rows banks writep pre post) nil))
  :hints (("Goal" :induct (s03-local-observer-bank-gates banks writep)
           :in-theory (e/d (s260-local-bank-rows s03-local-observer-bank-gates
                            s03-local-observer-scalar-groups-nonempty-p s03-all-observed-pins-zero-p
                            s260-core-pin s260-scalar-write-gate s260-observed-lane
                            s03-no-enabled-plane-in-an-all-zero-nonempty-group
                            s03-every-scalar-fetch-has-an-enable-when-its-width-is-positive)
                           (s260-pin s260-address-from-pins s260-pin-word s260-scalar-fetch-ports
                            s260-port-values s260-common-enable))))))

(local (defthmd s03-local-bank-gates-are-in-the-checked-work-enable-inventory
  (and (s03-local-observer-scalar-groups-nonempty-p *s14-model-banks*)
       (subsetp-equal (s03-local-observer-bank-gates *s14-model-banks* nil) *s03-parked-core-observed-gate-paths*)
       (subsetp-equal (s03-local-observer-bank-gates *s14-model-banks* t) *s03-parked-core-observed-gate-paths*))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-local-observer-bank-gates)
                                        (:e s03-local-observer-scalar-groups-nonempty-p) (:e subsetp-equal))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-disabled-local-banks-produce-no-read-or-write-rows
  (implies (s03-all-observed-pins-zero-p *s03-parked-core-observed-gate-paths* pre)
    (and (equal (s260-local-bank-rows *s14-model-banks* nil pre post) nil)
         (equal (s260-local-bank-rows *s14-model-banks* t pre post) nil)))
  :hints (("Goal"
           :use (s03-local-bank-gates-are-in-the-checked-work-enable-inventory
                 (:instance s03-zero-observed-pins-hold-for-a-subset
                            (paths (s03-local-observer-bank-gates *s14-model-banks* nil))
                            (all *s03-parked-core-observed-gate-paths*) (sample pre))
                 (:instance s03-zero-observed-pins-hold-for-a-subset
                            (paths (s03-local-observer-bank-gates *s14-model-banks* t))
                            (all *s03-parked-core-observed-gate-paths*) (sample pre))
                 (:instance s03-no-local-memory-event-when-all-its-gates-are-zero
                            (banks *s14-model-banks*) (writep nil))
                 (:instance s03-no-local-memory-event-when-all-its-gates-are-zero
                            (banks *s14-model-banks*) (writep t)))
           :in-theory (theory 'minimal-theory)))))

(local (defthmd s03-no-kv-row-event-when-the-half-bank-enables-are-zero
  (let ((gates (s260-bank-plane-ports 16 unit half (list (if writep "CEA" "CEB")))))
    (implies (and (consp gates) (s03-all-observed-pins-zero-p gates pre))
      (equal (s260-kv-half-row bank unit half writep pre post) nil)))
  :hints (("Goal"
           :in-theory (union-theories '(s260-kv-half-row s03-no-enabled-plane-in-an-all-zero-nonempty-group
                                        s260-observed-lane (:e equal))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-each-observed-half-bank-has-gates-in-the-work-enable-inventory
  (implies (and (member-equal unit '("kc_mem_bank" "vc_mem_bank"))
                (member-equal half '(0 1)))
    (let ((gates (s260-bank-plane-ports 16 unit half (list (if writep "CEA" "CEB")))))
      (and (consp gates) (subsetp-equal gates *s03-parked-core-observed-gate-paths*))))
  :hints (("Goal" :cases ((equal unit "kc_mem_bank") (equal half 0) writep)
           :in-theory (union-theories '(member-equal (:e equal) (:e s260-bank-plane-ports)
                                        (:e subsetp-equal) (:e cons) (:e consp))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-zeroed-physical-core-gates-suppress-every-kv-row-event
  (implies (and (s03-all-observed-pins-zero-p *s03-parked-core-observed-gate-paths* pre)
                (member-equal unit '("kc_mem_bank" "vc_mem_bank"))
                (member-equal half '(0 1)))
    (equal (s260-kv-half-row bank unit half writep pre post) nil))
  :hints (("Goal"
           :use (s03-each-observed-half-bank-has-gates-in-the-work-enable-inventory
                 s03-no-kv-row-event-when-the-half-bank-enables-are-zero
                 (:instance s03-zero-observed-pins-hold-for-a-subset
                            (paths (s260-bank-plane-ports 16 unit half (list (if writep "CEA" "CEB"))))
                            (all *s03-parked-core-observed-gate-paths*) (sample pre)))
           :in-theory (theory 'minimal-theory)))))

(local (defthmd s03-zeroed-physical-core-gates-suppress-rom-and-tape-reads
  (implies (s03-all-observed-pins-zero-p *s03-parked-core-observed-gate-paths* pre)
    (and (equal (s260-rom-rows pre post) nil)
         (equal (s260-tape-row nil pre post) nil)))
  :hints (("Goal"
           :use ((:instance s03-a-zero-observed-pin-is-zero-at-every-listed-path
                            (path '("core" . "weight_read")) (paths *s03-parked-core-observed-gate-paths*) (sample pre))
                 (:instance s03-a-zero-observed-pin-is-zero-at-every-listed-path
                            (path '("core" "rotary_rom" . "CE")) (paths *s03-parked-core-observed-gate-paths*) (sample pre))
                 (:instance s03-a-zero-observed-pin-is-zero-at-every-listed-path
                            (path '("core" "exponential" . "request_valid_i"))
                            (paths *s03-parked-core-observed-gate-paths*) (sample pre))
                 (:instance s03-a-zero-observed-pin-is-zero-at-every-listed-path
                            (path '("tape_ram" . "CEB")) (paths *s03-parked-core-observed-gate-paths*) (sample pre)))
           :in-theory (union-theories '(s260-rom-rows s260-tape-row s260-core-pin s260-observed-lane
                                        (:e member-equal) (:e equal) (:e append) (:e cons))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-an-empty-read-list-is-unchanged-by-operand-ordering
  (equal (s260-reorder-source-reads roles nil) nil)
  :hints (("Goal" :induct (len roles)
           :in-theory (enable s260-reorder-source-reads)))))

(local (defthmd s03-removing-the-only-tape-write-leaves-no-core-rows
  (equal (take (- (len (append tape nil)) (len tape)) (append tape nil)) nil)
  :hints (("Goal" :in-theory (enable acl2::len-of-append take)))))

(defthmd s03-zeroed-core-work-gates-preserve-only-the-physical-tape-write-row
  (implies (and (s03-all-observed-pins-zero-p *s03-parked-core-observed-gate-paths* pre)
                (equal (s260-pin '("core" "divider" . "busy_q") post) 0)
                (equal (s260-pin '("core" "root" . "busy_q") post) 0))
    (equal (s03-core-effect-observation pre post owner earlier-reads) (mv nil nil (s260-tape-row t pre post))))
  :hints (("Goal"
           :use ((:instance s03-a-zero-observed-pin-is-zero-at-every-listed-path
                            (path '("core" . "issue")) (paths *s03-parked-core-observed-gate-paths*) (sample pre))
                 s03-disabled-core-issue-with-idle-iterative-post-ports-emits-no-arithmetic-issue
                 s03-disabled-local-banks-produce-no-read-or-write-rows
                 s03-zeroed-physical-core-gates-suppress-rom-and-tape-reads)
           :in-theory (union-theories '(s03-core-effect-observation s260-source-access-rows s260-core-pin
                                        s03-zeroed-physical-core-gates-suppress-every-kv-row-event
                                        s260-effect-rows s260-issue-events s03-removing-the-only-tape-write-leaves-no-core-rows
                                        s03-an-empty-read-list-is-unchanged-by-operand-ordering
                                        binary-append endp car-cons cdr-cons
                                        (:e len) (:e member-equal) (:e append) (:e binary-+) (:e cons)
                                        (:e equal) (:e zp) (:e unary--))
                                      (theory 'minimal-theory))
           :do-not-induct t)))


(defthmd s03-zeroed-observed-work-gates-preserve-no-core-or-tape-events
  (implies (and (s03-all-observed-pins-zero-p *s03-observed-reset-pre-paths* pre)
                (equal (s260-pin '("core" "divider" . "busy_q") post) 0)
                (equal (s260-pin '("core" "root" . "busy_q") post) 0))
    (equal (s03-core-effect-observation pre post owner earlier-reads) (mv nil nil nil)))
  :hints (("Goal"
           :use ((:instance s03-zero-observed-pins-hold-for-a-subset
                            (paths *s03-parked-core-observed-gate-paths*)
                            (all *s03-observed-reset-pre-paths*) (sample pre))
                 (:instance s03-a-zero-observed-pin-is-zero-at-every-listed-path
                            (path '("tape_ram" . "CEA")) (paths *s03-observed-reset-pre-paths*) (sample pre))
                 s03-zeroed-core-work-gates-preserve-only-the-physical-tape-write-row)
           :in-theory (union-theories '(s260-tape-row s260-observed-lane
                                        (:e subsetp-equal) (:e member-equal) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t)))
