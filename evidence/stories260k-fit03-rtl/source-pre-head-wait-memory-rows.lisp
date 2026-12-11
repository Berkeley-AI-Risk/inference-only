(in-package "SV")
(include-book "source-sampled-quiet-core-effects"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-wait-work-gates"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "std/lists/sets" :dir :system))
(local (include-book "std/lists/append" :dir :system))

; At age one, the indexed ROM access can still be enabled. The scalar,
; scratch and K/V gate proofs use only the ordinary physical gate inventory.

(local (defthm s03-zero-observed-pins-of-an-appended-path-list
  (iff (s03-all-observed-pins-zero-p (append a b) sample)
       (and (s03-all-observed-pins-zero-p a sample) (s03-all-observed-pins-zero-p b sample)))
  :hints (("Goal" :induct (len a)
           :in-theory (enable s03-all-observed-pins-zero-p)))))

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
       (subsetp-equal (s03-local-observer-bank-gates *s14-model-banks* nil) *s03-wait-ordinary-enable-paths*)
       (subsetp-equal (s03-local-observer-bank-gates *s14-model-banks* t) *s03-wait-ordinary-enable-paths*))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-local-observer-bank-gates)
                                        (:e s03-local-observer-scalar-groups-nonempty-p) (:e subsetp-equal))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-disabled-local-banks-produce-no-read-or-write-rows
  (implies (s03-all-observed-pins-zero-p *s03-wait-ordinary-enable-paths* pre)
    (and (equal (s260-local-bank-rows *s14-model-banks* nil pre post) nil)
         (equal (s260-local-bank-rows *s14-model-banks* t pre post) nil)))
  :hints (("Goal"
           :use (s03-local-bank-gates-are-in-the-checked-work-enable-inventory
                 (:instance s03-zero-observed-pins-hold-for-a-subset
                            (paths (s03-local-observer-bank-gates *s14-model-banks* nil))
                            (all *s03-wait-ordinary-enable-paths*) (sample pre))
                 (:instance s03-zero-observed-pins-hold-for-a-subset
                            (paths (s03-local-observer-bank-gates *s14-model-banks* t))
                            (all *s03-wait-ordinary-enable-paths*) (sample pre))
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
      (and (consp gates) (subsetp-equal gates *s03-wait-ordinary-enable-paths*))))
  :hints (("Goal" :cases ((equal unit "kc_mem_bank") (equal half 0) writep)
           :in-theory (union-theories '(member-equal (:e equal) (:e s260-bank-plane-ports)
                                        (:e subsetp-equal) (:e cons) (:e consp))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-zeroed-physical-core-gates-suppress-every-kv-row-event
  (implies (and (s03-all-observed-pins-zero-p *s03-wait-ordinary-enable-paths* pre)
                (member-equal unit '("kc_mem_bank" "vc_mem_bank"))
                (member-equal half '(0 1)))
    (equal (s260-kv-half-row bank unit half writep pre post) nil))
  :hints (("Goal"
           :use (s03-each-observed-half-bank-has-gates-in-the-work-enable-inventory
                 s03-no-kv-row-event-when-the-half-bank-enables-are-zero
                 (:instance s03-zero-observed-pins-hold-for-a-subset
                            (paths (s260-bank-plane-ports 16 unit half (list (if writep "CEA" "CEB"))))
                            (all *s03-wait-ordinary-enable-paths*) (sample pre)))
           :in-theory (theory 'minimal-theory)))))


(local (defthmd s03-an-inactive-tape-read-gate-emits-no-row
  (implies (equal (s260-pin '("tape_ram" . "CEB") pre) 0)
    (equal (s260-tape-row nil pre post) nil))
  :hints (("Goal"
           :in-theory (union-theories '(s260-tape-row s260-observed-lane (:e equal))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-appending-no-rows-to-a-singleton-keeps-the-singleton
  (equal (append (list row) nil) (list row))
  :hints (("Goal" :in-theory (enable binary-append)))))

(local (defthmd s03-appending-no-rows-to-the-service-tape-write-keeps-that-row
  (equal (append (s260-tape-row t pre post) nil)
         (s260-tape-row t pre post))
  :hints (("Goal"
           :in-theory (union-theories '(s260-tape-row s260-observed-lane s03-appending-no-rows-to-a-singleton-keeps-the-singleton
                                        (:e equal) (:e binary-append))
                                      (theory 'minimal-theory))))))

(defthmd s03-the-ordinary-wait-gates-leave-only-the-rom-read-and-service-tape-write-rows
  (implies (s03-all-observed-pins-zero-p *s03-wait-ordinary-enable-paths* pre)
    (and (equal (s260-source-access-rows nil pre post) (s260-rom-rows pre post))
         (equal (s260-source-access-rows t pre post) (s260-tape-row t pre post))))
  :hints (("Goal"
           :use (s03-disabled-local-banks-produce-no-read-or-write-rows
                 (:instance s03-a-zero-observed-pin-is-zero-at-every-listed-path
                            (path '("tape_ram" . "CEB"))
                            (paths *s03-wait-ordinary-enable-paths*) (sample pre)))
           :in-theory (union-theories '(s260-source-access-rows s03-an-inactive-tape-read-gate-emits-no-row
                                        s03-appending-no-rows-to-the-service-tape-write-keeps-that-row s03-zeroed-physical-core-gates-suppress-every-kv-row-event
                                        binary-append endp (:e equal) (:e member-equal) (:e binary-append))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
