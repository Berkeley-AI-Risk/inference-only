(in-package "SV")
(include-book "source-pre-head-retirement-read-gates"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "std/lists/sets" :dir :system))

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


(local (defun s03-each-retirement-scalar-has-a-positive-width-p (banks)
  (if (endp banks) t
    (and (or (not (cadddr (car banks))) (not (zp (nth 4 (car banks)))))
         (s03-each-retirement-scalar-has-a-positive-width-p (cdr banks))))))

(local (defthmd s03-a-zero-read-port-inventory-suppresses-local-memory-rows
  (implies (and (s03-each-retirement-scalar-has-a-positive-width-p banks)
                (s03-all-observed-pins-zero-p (s03-local-bank-read-enable-paths banks) pre))
    (equal (s260-local-bank-rows banks nil pre post) nil))
  :hints (("Goal" :induct (s03-local-bank-read-enable-paths banks)
           :in-theory (e/d (s260-local-bank-rows s03-local-bank-read-enable-paths
                            s03-each-retirement-scalar-has-a-positive-width-p s03-all-observed-pins-zero-p
                            s260-core-pin s260-observed-lane s03-no-enabled-plane-in-an-all-zero-nonempty-group
                            s03-every-scalar-fetch-has-an-enable-when-its-width-is-positive)
                           (s260-pin s260-address-from-pins s260-pin-word s260-scalar-fetch-ports
                            s260-port-values s260-common-enable))))))

(local (defthmd s03-the-retirement-read-list-covers-the-ordinary-banks
  (and (s03-each-retirement-scalar-has-a-positive-width-p *s14-model-banks*)
       (subsetp-equal (s03-local-bank-read-enable-paths *s14-model-banks*)
                      *s03-retirement-read-and-issue-paths*))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-local-bank-read-enable-paths) (:e subsetp-equal)
                                        (:e s03-each-retirement-scalar-has-a-positive-width-p))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-zero-retirement-read-gates-suppress-all-local-read-rows
  (implies (s03-all-observed-pins-zero-p *s03-retirement-read-and-issue-paths* pre)
    (equal (s260-local-bank-rows *s14-model-banks* nil pre post) nil))
  :hints (("Goal"
           :use (s03-the-retirement-read-list-covers-the-ordinary-banks
                 (:instance s03-zero-observed-pins-hold-for-a-subset
                            (paths (s03-local-bank-read-enable-paths *s14-model-banks*))
                            (all *s03-retirement-read-and-issue-paths*) (sample pre))
                 (:instance s03-a-zero-read-port-inventory-suppresses-local-memory-rows
                            (banks *s14-model-banks*)))
           :in-theory (theory 'minimal-theory)))))

(local (defthmd s03-the-retirement-read-list-covers-every-kv-read-plane
  (implies (and (member-equal unit '("kc_mem_bank" "vc_mem_bank")) (member-equal half '(0 1)))
    (let ((gates (s260-bank-plane-ports 16 unit half '("CEB"))))
      (and (consp gates) (subsetp-equal gates *s03-retirement-read-and-issue-paths*))))
  :hints (("Goal" :cases ((equal unit "kc_mem_bank") (equal half 0))
           :in-theory (union-theories '(member-equal (:e equal) (:e s260-bank-plane-ports)
                                        (:e subsetp-equal) (:e cons) (:e consp))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-zero-retirement-read-gates-suppress-each-kv-read-row
  (implies (and (member-equal unit '("kc_mem_bank" "vc_mem_bank")) (member-equal half '(0 1))
                (s03-all-observed-pins-zero-p *s03-retirement-read-and-issue-paths* pre))
    (equal (s260-kv-half-row bank unit half nil pre post) nil))
  :hints (("Goal"
           :use (s03-the-retirement-read-list-covers-every-kv-read-plane
                 (:instance s03-zero-observed-pins-hold-for-a-subset
                            (paths (s260-bank-plane-ports 16 unit half '("CEB")))
                            (all *s03-retirement-read-and-issue-paths*) (sample pre)))
           :in-theory (union-theories '(s260-kv-half-row s03-no-enabled-plane-in-an-all-zero-nonempty-group
                                        s260-observed-lane (:e equal))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-zero-retirement-read-gates-suppress-tape-and-rom-reads
  (implies (s03-all-observed-pins-zero-p *s03-retirement-read-and-issue-paths* pre)
    (and (equal (s260-rom-rows pre post) nil) (equal (s260-tape-row nil pre post) nil)))
  :hints (("Goal"
           :use ((:instance s03-a-zero-observed-pin-is-zero-at-every-listed-path
                            (path '("tape_ram" . "CEB")) (paths *s03-retirement-read-and-issue-paths*) (sample pre))
                 (:instance s03-a-zero-observed-pin-is-zero-at-every-listed-path
                            (path '("core" . "weight_read")) (paths *s03-retirement-read-and-issue-paths*) (sample pre))
                 (:instance s03-a-zero-observed-pin-is-zero-at-every-listed-path
                            (path '("core" "rotary_rom" . "CE")) (paths *s03-retirement-read-and-issue-paths*) (sample pre))
                 (:instance s03-a-zero-observed-pin-is-zero-at-every-listed-path
                            (path '("core" "exponential" . "request_valid_i"))
                            (paths *s03-retirement-read-and-issue-paths*) (sample pre)))
           :in-theory (union-theories '(s260-rom-rows s260-tape-row s260-core-pin s260-observed-lane
                                        (:e member-equal) (:e equal) (:e binary-append))
                                      (theory 'minimal-theory))))))

(defthmd s03-zero-retirement-read-and-issue-gates-produce-no-read-rows-and-no-combinational-issue
  (implies (s03-all-observed-pins-zero-p *s03-retirement-read-and-issue-paths* pre)
    (and (equal (s260-source-access-rows nil pre post) nil)
         (equal (s260-core-pin "issue" pre) 0)))
  :hints (("Goal"
           :use (s03-zero-retirement-read-gates-suppress-all-local-read-rows
                 s03-zero-retirement-read-gates-suppress-tape-and-rom-reads
                 (:instance s03-a-zero-observed-pin-is-zero-at-every-listed-path
                            (path '("core" . "issue")) (paths *s03-retirement-read-and-issue-paths*) (sample pre)))
           :in-theory (union-theories '(s260-source-access-rows s260-core-pin
                                        s03-zero-retirement-read-gates-suppress-each-kv-read-row
                                        (:e member-equal) (:e equal) (:e binary-append))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
