(in-package "SV")
(include-book "source-sampled-pre-head-slot-entry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-pre-head-plan-boundary"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/append" :dir :system))

(defthmd s03-a-related-pre-head-slot-enters-the-reference-with-a-live-instruction-before-the-logit-plan
  (b* (((list prior & & sampled) frame)
       (rom (acl2::stories260k-fixed-rom))
       (plan (acl2::tp-get :plan sampled)))
    (implies (s03-related-pre-head-slot-entry-p frame tail marks)
      (and (< 2 (len plan))
           (< (nfix (acl2::tp-get :index sampled)) (acl2::tp-count (car plan)))
           (equal (acl2::tp-get :age sampled) (cadddr (s03-pre-head-saved-cursor prior)))
           (acl2::s03-sampled-latched-transaction-matches-p rom sampled)
           (not (acl2::tp-get :tx sampled)))))
  :hints (("Goal"
           :use ((:instance acl2::s03-before-the-logit-clear-pass-the-reference-greedy-schedule-has-at-least-five-blocks
                            (acl2::pc (caddr (s03-pre-head-saved-cursor (car frame))))
                            (acl2::ell (nth 7 (s03-pre-head-saved-cursor (car frame))))
                            (acl2::pos (nth 8 (s03-pre-head-saved-cursor (car frame))))
                            (acl2::limit (nth 9 (s03-pre-head-saved-cursor (car frame)))))
                 (:instance acl2::len-of-append
                            (acl2::x (acl2::tp-get :plan (cadddr frame))) (acl2::y tail)))
           :expand ((:free (b) (append (acl2::tp-get :plan (cadddr frame)) b)))
           :in-theory (union-theories '(s03-related-pre-head-slot-entry-p s03-matched-pre-issue-intake-frame-p
                                        s03-sampled-pre-head-memory-matches-p s03-sampled-source-cursor-aligned-p
                                        acl2::s03-sampled-core-fresh-shadow-p acl2::s03-reference-core-matches-p
                                        acl2::s03-reference-core-data acl2::m5d-engine-valid
                                        acl2::m5d-reference-cursor acl2::m5d-logical-cursor
                                        car-cons cdr-cons cons-equal nth acl2::commutativity-of-+
                                        (:e binary-+) (:e zp) (:e <) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
