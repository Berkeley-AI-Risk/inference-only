(in-package "SV")
(include-book "source-core-effect-observer"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/take" :dir :system))

(defund s03-head-mac-read-rows (row column dot weight activation)
  (list (list :logit (list :logit row) dot)
        (list :weights (list :rom :emb 0 row column) weight)
        (list :n (list :n column) activation)))

(local (defthmd s03-the-fitted-head-mac-decodes-the-logit-weight-normalized-order
  (equal (nth 99 *s260-mux-roles*) '(:mac (:logit :weights :n)))
  :hints (("Goal" :in-theory (union-theories '((:e nth) (:e equal)) (theory 'minimal-theory))))))

(defthmd s03-the-mac-observer-reorders-the-physical-bank-rows-into-the-decoded-operand-order
  (let ((rows (s03-head-mac-read-rows row column dot weight activation)))
    (and (equal (s260-reorder-source-reads (cadr (nth 99 *s260-mux-roles*))
                                           (list (caddr rows) (car rows) (cadr rows)))
                rows)
         (equal (s260-reorder-source-reads (cadr (nth 99 *s260-mux-roles*)) nil) nil)))
  :hints (("Goal"
           :use s03-the-fitted-head-mac-decodes-the-logit-weight-normalized-order
           :in-theory (union-theories '(s03-head-mac-read-rows s260-reorder-source-reads
                                        assoc-equal remove1-equal car-cons cdr-cons
                                        (:e equal) (:e endp) (:e consp))
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(local (defthmd s03-the-tied-mac-observer-names-the-selected-logit-row-as-its-issue-destination
  (implies (and (natp row) (equal (s260-core-pin "logit_wa" pre) row))
    (equal (s260-source-issue-target 99 pre) (list :logit row)))
  :hints (("Goal"
           :in-theory (e/d (s260-source-issue-target s260-observed-destinations s260-address-from-pins natp)
                           (s260-core-pin))
           :do-not-induct t))))

(local (defthmd s03-the-three-mac-operand-words-project-the-first-three-actual-muxes
  (equal (take 3 (s260-port-values (s260-operand-outputs) pre))
         (list (s260-core-pin "arg0" pre) (s260-core-pin "arg1" pre) (s260-core-pin "arg2" pre)))
  :hints (("Goal"
           :in-theory (enable s260-port-values s260-core-pin s260-pin take
                              (:e s260-operand-outputs))))))

(defthmd s03-the-core-observer-of-a-tied-mac-orders-the-reads-and-uses-their-addresses-for-its-issue
  (b* ((rows (s03-head-mac-read-rows row column dot weight activation))
       (reads (if (equal age 0) rows nil))
       (dest (list :logit row))
       (writes (if (equal age 7) (list (list :logit dest result)) nil))
       (args (list (list dest dot) (list (list :rom :emb 0 row column) weight)
                   (list (list :n column) activation))))
    (implies (and (equal (s260-core-pin "pc" pre) 99) (equal (s260-core-pin "op" pre) 6)
                  (equal (s260-core-pin "logit_wa" pre) row) (natp row)
                  (equal (s260-source-access-rows nil pre post)
                         (if (equal age 0) (list (caddr rows) (car rows) (cadr rows)) nil))
                  (equal (s260-source-access-rows t pre post) writes) (equal (s260-tape-row t pre post) nil)
                  (equal (s260-issued-computation pre post) (if (equal age 2) '(:trained) nil))
                  (implies (equal age 2)
                    (and (equal earlier-reads rows)
                         (equal (s260-pin-word (s260-core-pin "arg0" pre) 64 t) dot)
                         (equal (s260-pin-word (s260-core-pin "arg1" pre) 64 t) weight)
                         (equal (s260-pin-word (s260-core-pin "arg2" pre) 64 t) activation))))
      (equal (s03-core-effect-observation pre post owner earlier-reads)
             (mv (cond ((equal age 0) (s260-effect-rows :read owner rows))
                       ((equal age 2) (list (list :issue owner :mac args dest)))
                       ((equal age 7) (list (list :write owner dest result)))
                       (t nil))
                 reads nil))))
  :hints (("Goal" :cases ((equal age 0) (equal age 2) (equal age 7))
           :use (s03-the-mac-observer-reorders-the-physical-bank-rows-into-the-decoded-operand-order
                 s03-the-tied-mac-observer-names-the-selected-logit-row-as-its-issue-destination
                 s03-the-three-mac-operand-words-project-the-first-three-actual-muxes)
           :in-theory (union-theories '(s03-core-effect-observation s03-head-mac-read-rows s260-observed-args
                                        s260-issue-events s260-effect-rows binary-append len take
                                        assoc-equal car-cons cdr-cons (:e nth) (:e natp) (:e s260-operation-arity)
                                        (:e len) (:e endp) (:e zp) (:e binary-+) (:e unary--)
                                        (:e equal) (:e consp) (:e member-equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
