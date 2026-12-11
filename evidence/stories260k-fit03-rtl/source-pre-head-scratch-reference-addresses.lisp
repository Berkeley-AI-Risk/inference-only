(in-package "SV")
(include-book "source-pre-head-scratch-bounds"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-observed-accesses" :dir :fit14-greedy-rtl
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defconst *s03-ordinary-reference-bank-layout*
  (pairlis$ '(:x :n :q :k :v :out :score :prob :max :sum :att :gate :up :logit) *s260-local-arrays*))

(defund s03-ordinary-reference-bank-row (bank)
  (cdr (assoc-equal bank *s03-ordinary-reference-bank-layout*)))

(defund s03-ordinary-reference-address-from-flat (bank flat)
  (if (member-eq bank '(:score :prob)) (list bank (logtail 7 flat) (loghead 7 flat))
    (list bank flat)))

(defthmd s03-an-ordinary-physical-port-address-agrees-with-the-decoded-reference-key
  (implies (and (s03-ordinary-reference-bank-row bank) (natp flat))
    (equal (s03-ordinary-reference-address-from-flat bank flat) (s260-address-from-pins bank flat)))
  :hints (("Goal"
           :use ((:instance bitops::mod-to-loghead (bitops::n 7) (bitops::i flat))
                 (:instance bitops::floor-to-logtail (bitops::n 7) (bitops::i flat)))
           :in-theory (e/d (s03-ordinary-reference-bank-row s03-ordinary-reference-address-from-flat
                            s260-address-from-pins (:e ash) assoc-equal member-equal)
                           (floor mod logtail loghead))
           :do-not-induct t)))

(defun s03-ordinary-reference-read-keys (bank templates indexes)
  (if (endp templates) nil
    (let ((more (s03-ordinary-reference-read-keys bank (cdr templates) indexes)))
      (if (equal bank (caar templates))
          (cons (acl2::tp-address (car templates) indexes) more)
        more))))

(defun s03-each-ordinary-reference-read-is-the-sampled-key-p (reads key)
  (if (endp reads) t
    (and (equal (car reads) key)
         (s03-each-ordinary-reference-read-is-the-sampled-key-p (cdr reads) key))))

(defund s03-ordinary-scratch-controls-match-transaction-keys-p (bank controls age live store instruction indexes)
  (b* (((list readp read-address writep write-address) controls)
       (reads (s03-ordinary-reference-read-keys bank (cddr instruction) indexes))
       (destination (acl2::tp-address (cadr instruction) indexes))
       (fetch (and (equal live 1) (equal age 0) (consp reads)))
       (write (and (equal store 1) (equal bank (car destination)))))
    (and (equal readp (if fetch 1 0)) (equal writep (if write 1 0))
         (implies fetch
           (s03-each-ordinary-reference-read-is-the-sampled-key-p reads
             (s03-ordinary-reference-address-from-flat bank read-address)))
         (implies write (equal (s03-ordinary-reference-address-from-flat bank write-address) destination)))))

(local (defun s03-all-ordinary-scratch-controls-match-the-transaction-p (layout pc age live store bindings indexes)
  (if (endp layout) t
    (let* ((bank (caar layout)) (row (cdar layout))
           (instruction (nth pc *s14-pc-insns*))
           (controls (s03-pre-head-ordinary-scratch-controls row pc age live store bindings)))
      (and (s03-ordinary-scratch-controls-match-transaction-keys-p bank controls age live store instruction indexes)
           (s03-all-ordinary-scratch-controls-match-the-transaction-p (cdr layout) pc age live store bindings indexes))))))

(local (defthmd s03-the-ordinary-scratch-contract-vector-implies-the-selected-bank-contract
  (implies (and (assoc-equal bank layout)
                (s03-all-ordinary-scratch-controls-match-the-transaction-p layout pc age live store bindings indexes))
    (s03-ordinary-scratch-controls-match-transaction-keys-p bank
      (s03-pre-head-ordinary-scratch-controls (cdr (assoc-equal bank layout)) pc age live store bindings)
      age live store (nth pc *s14-pc-insns*) indexes))
  :hints (("Goal"
           :induct (s03-all-ordinary-scratch-controls-match-the-transaction-p layout pc age live store bindings indexes)
           :in-theory (e/d (s03-all-ordinary-scratch-controls-match-the-transaction-p assoc-equal)
                           (s03-ordinary-scratch-controls-match-transaction-keys-p s03-pre-head-ordinary-scratch-controls nth))))))

(local (defthmd s03-a-reference-ordinary-scratch-bank-has-an-actual-physical-array
  (implies (s03-ordinary-reference-bank-row bank)
    (member-equal (s03-ordinary-reference-bank-row bank) *s260-local-arrays*))
  :hints (("Goal" :in-theory (enable s03-ordinary-reference-bank-row assoc-equal member-equal)))))

(local (defun s03-ordinary-address-keys-event-name (count)
  (acl2::packn-pos (list 's03-ordinary-transaction-keys-checked-below-pc- count) 's03-ordinary-address-keys-event-name)))

(local (defun s03-ordinary-address-keys-events (count)
  (if (zp count) nil
    (let* ((site (1- count))
           (site-name (acl2::packn-pos (list 's03-ordinary-transaction-keys-checked-at-pc- site) 's03-ordinary-address-keys-event-name)))
      (list*
       `(local (defthm ,(s03-ordinary-address-keys-event-name count)
          (implies (and (natp pc) (< pc ,count)
                        (s14-progress-domain (list 1 0 pc age i j k ell pos limit)) (bitp live) (bitp store))
            (s03-all-ordinary-scratch-controls-match-the-transaction-p *s03-ordinary-reference-bank-layout*
              pc age live store (s03-reference-scratch-address-environment pc i j k ell pos 0 0)
              (pairlis$ '(acl2::i acl2::j acl2::k acl2::ell acl2::pos) (list i j k ell pos))))
          :hints (("Goal"
                   :cases ((equal pc ,site))
                   :use (,site-name ,@(if (zp site) nil (list (s03-ordinary-address-keys-event-name site))))
                   :in-theory (union-theories '(natp (:e <)) (theory 'minimal-theory))
                   :do-not-induct t))
          :rule-classes nil))
       `(local (fgl::def-fgl-thm ,site-name
          (implies (and (s14-progress-domain (list 1 0 ,site age i j k ell pos limit)) (bitp live) (bitp store))
            (s03-all-ordinary-scratch-controls-match-the-transaction-p *s03-ordinary-reference-bank-layout*
              ,site age live store (s03-reference-scratch-address-environment ,site i j k ell pos 0 0)
              (pairlis$ '(acl2::i acl2::j acl2::k acl2::ell acl2::pos) (list i j k ell pos))))
          :rule-classes nil))
       (s03-ordinary-address-keys-events site))))))

(make-event (cons 'progn (reverse (s03-ordinary-address-keys-events 98))))

(defthm stories260k-fit03-every-live-ordinary-scratch-port-addresses-its-reference-transaction-keys
  (b* ((row (s03-ordinary-reference-bank-row bank))
       (controls (s03-pre-head-ordinary-scratch-controls row pc age live store
                   (s03-reference-scratch-address-environment pc i j k ell pos token arg0)))
       (indexes (pairlis$ '(acl2::i acl2::j acl2::k acl2::ell acl2::pos) (list i j k ell pos))))
    (implies (and row (natp pc) (< pc 98) (s14-progress-domain (list 1 0 pc age i j k ell pos limit))
                  (bitp live) (bitp store))
      (s03-ordinary-scratch-controls-match-transaction-keys-p bank controls age live store
        (nth pc *s14-pc-insns*) indexes)))
  :hints (("Goal"
           :use (s03-ordinary-transaction-keys-checked-below-pc-98
                 s03-a-reference-ordinary-scratch-bank-has-an-actual-physical-array
                 (:instance s03-the-ordinary-scratch-contract-vector-implies-the-selected-bank-contract
                            (layout *s03-ordinary-reference-bank-layout*)
                            (bindings (s03-reference-scratch-address-environment pc i j k ell pos 0 0))
                            (indexes (pairlis$ '(acl2::i acl2::j acl2::k acl2::ell acl2::pos) (list i j k ell pos))))
                 (:instance s03-ordinary-pre-head-scratch-controls-only-depend-on-the-canonical-cursor-and-strobes
                            (row (s03-ordinary-reference-bank-row bank))))
           :in-theory (union-theories '(s03-ordinary-reference-bank-row) (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
