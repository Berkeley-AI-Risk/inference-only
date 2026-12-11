(in-package "SV")
(include-book "source-sampled-pre-head-related-first-fetch"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-related-intake-pair"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthm s03-a-true-list-of-at-most-two-pins-has-its-exact-intake-shape
  (implies (and (true-listp pins) (<= (len pins) 2))
    (and (implies (equal (len pins) 0) (equal pins nil))
         (implies (equal (len pins) 1) (equal pins (list (car pins))))
         (implies (equal (len pins) 2) (equal pins (list (car pins) (cadr pins))))
         (member-equal (len pins) '(0 1 2))))
  :rule-classes nil
  :hints (("Goal"
           :expand ((len pins) (len (cdr pins)) (len (cddr pins)))
           :in-theory (enable len true-listp)
           :do-not-induct t))))

(defthmd stories260k-fit03-a-short-released-intake-prefix-matches-and-retains-the-intake-relation
  (b* (((list prior edge ghost sampled) frame)
       (rom (acl2::stories260k-fixed-rom))
       (next (s03-sampled-hold-frame-after-pins pins frame))
       (start (list 1 0 pc 0 i j k ell pos limit))
       (finish (list 1 0 pc (len pins) i j k ell pos limit)))
    (implies (and (s03-matched-pre-issue-intake-frame-p frame start tail marks)
                  (s03-working-hold-command-frame-p frame)
                  (acl2::m5dp-token-list-p (acl2::tp-get :tape sampled))
                  (true-listp pins) (<= (len pins) 2)
                  (acl2::tp-pins-p pins)
                  (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p pins edge rom sampled))
      (and (s03-source-and-reference-clocks-agree-p pins prior edge ghost rom sampled)
           (s03-matched-pre-issue-intake-frame-p next finish tail marks)
           (s03-working-hold-command-frame-p next))))
  :hints (("Goal"
           :cases ((equal (len pins) 0) (equal (len pins) 1))
           :use (s03-a-true-list-of-at-most-two-pins-has-its-exact-intake-shape
                 (:instance stories260k-fit03-one-binary-released-fetch-pin-matches-its-record-and-reaches-the-wait-frame
                            (pin (car pins)))
                 (:instance stories260k-fit03-two-binary-released-intake-pins-match-the-records-and-establish-the-complete-issue-frame
                            (fetch-pin (car pins)) (wait-pin (cadr pins))))
           :expand ((:free (src edge ghost rom sampled)
                      (s03-source-and-reference-clocks-agree-p nil src edge ghost rom sampled))
                    (:free (frm) (s03-sampled-hold-frame-after-pins nil frm))
                    (:free (pin frm) (s03-sampled-hold-frame-after-pins (list pin) frm))
                    (:free (pin second frm) (s03-sampled-hold-frame-after-pins (list pin second) frm))
                    (:free (pin) (acl2::tp-pins-p (list pin)))
                    (:free (pin edge rom ref)
                      (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p (list pin) edge rom ref)))
           :in-theory (union-theories '(endp car-cons cdr-cons member-equal (:e len) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
