(in-package "SV")
(include-book "source-sampled-pre-head-scratch-issue"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-ordinary-issue-recipe"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-the-numbered-ordinary-operand-is-among-the-decoded-keys-for-its-bank
  (let* ((template (nth arg operands))
         (bank (car template))
         (key (acl2::tp-address template indexes)))
    (implies (and (natp arg) (< arg (len operands)))
      (member-equal key (s03-ordinary-reference-read-keys bank operands indexes))))
  :hints (("Goal"
           :induct (nth arg operands)
           :in-theory (e/d (nth s03-ordinary-reference-read-keys member-equal)
                           (acl2::tp-address))))))

(local (defthmd s03-an-ordinary-array-output-key-names-its-issue-source-contact
  (equal (svex-env-lookup (s260-array-q-key name) pre)
         (s03-head-contact (str::cat name "_q") pre))
  :hints (("Goal"
           :in-theory (union-theories '(s260-array-q-key s03-head-contact) (theory 'minimal-theory))))))

(defthm stories260k-fit03-the-physical-issue-vector-encodes-each-ordinary-argument-of-the-active-sampled-transaction
  (b* (((mv fetched fetch &) (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
       ((mv waited waiting &) (s03-work-edge (s03-source-edge-environment fetched wait-pin common)))
       ((mv & issue &) (s03-work-edge (s03-source-edge-environment waited issue-pin common)))
       (entry (list 1 0 pc 0 i j k ell pos limit))
       (decoded (acl2::s03-sampled-decoded-instruction sampled))
       (operands (cddar decoded))
       (template (nth arg operands))
       (bank (car template))
       (row (s03-ordinary-reference-bank-row bank))
       (key (acl2::tp-address template (cadr decoded)))
       (word (acl2::tp-read key (acl2::tp-get :ram sampled) nil nil)))
    (implies (and row (natp arg) (< arg 4) (< arg (len operands)) (signed-byte-p (cadr row) word)
                  (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (equal (s03-pre-head-saved-cursor prior) entry)
                  (consp (acl2::tp-get :plan sampled)) (natp pc) (< pc 98)
                  (equal (car fetch-pin) 1) (equal (s03-head-contact "cancel" fetch) 0)
                  (equal (car wait-pin) 1) (equal (s03-head-contact "cancel" waiting) 0)
                  (equal (car issue-pin) 1) (equal (s03-head-contact "cancel" issue) 0)
                  (acl2::s03-scratch-state-ready-p sampled marks)
                  (s03-marked-ordinary-banks-agree-p prior (acl2::tp-get :ram sampled) marks))
      (equal (nth arg (s03-measured-paths (s260-operand-outputs) issue))
             (loghead 64 word))))
  :hints (("Goal"
           :use ((:instance s03-the-selected-pre-head-template-has-the-numbered-site-arguments (age 0))
                 (:instance s03-the-numbered-ordinary-operand-is-among-the-decoded-keys-for-its-bank
                            (operands (cddar (acl2::s03-sampled-decoded-instruction sampled)))
                            (indexes (cadr (acl2::s03-sampled-decoded-instruction sampled))))
                 (:instance stories260k-fit03-two-released-intake-clocks-deliver-each-requested-sampled-scratch-operand-to-issue
                            (bank (car (nth arg (cddar (acl2::s03-sampled-decoded-instruction sampled)))))
                            (key (acl2::tp-address (nth arg (cddar (acl2::s03-sampled-decoded-instruction sampled)))
                                                   (cadr (acl2::s03-sampled-decoded-instruction sampled)))))
                 (:instance stories260k-fit03-an-ordinary-scratch-issue-argument-encodes-its-matching-signed-reference-word
                            (env (s03-source-edge-environment
                                  (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                    (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
                                    wait-pin common)))
                                  issue-pin common))
                            (word (acl2::tp-read
                                   (acl2::tp-address (nth arg (cddar (acl2::s03-sampled-decoded-instruction sampled)))
                                                     (cadr (acl2::s03-sampled-decoded-instruction sampled)))
                                   (acl2::tp-get :ram sampled) nil nil))))
           :in-theory (union-theories '(s03-an-ordinary-array-output-key-names-its-issue-source-contact)
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
