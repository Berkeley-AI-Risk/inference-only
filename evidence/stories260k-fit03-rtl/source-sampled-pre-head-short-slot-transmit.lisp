(in-package "SV")
(include-book "source-sampled-pre-head-partial-slot-boundary"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-either-live-arithmetic-frame-has-an-idle-reference-transmitter
  (implies (or (s03-matched-pre-issue-intake-frame-p frame cursor tail marks)
               (s03-matched-sampled-hold-frame-p frame cursor tail marks idle))
    (not (acl2::tp-get :tx (cadddr frame))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-matched-pre-issue-intake-frame-p s03-matched-sampled-hold-frame-p)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (source '(car frame)) (edge '(cadr frame)) (ghost '(caddr frame)) (ref '(cadddr frame))
       (cursor `(s03-pre-head-saved-cursor ,source))
       (prior-fields `((prior ,source) (edge ,edge) (ghost ,ghost) (sampled ,ref)
                       (greedy (car (cddddr frame))) (shadow (cadr (cddddr frame)))
                       (dirty (caddr (cddddr frame))) (tx-cursor (cadddr (cddddr frame)))))
       (i `(nth 4 ,cursor)) (j `(nth 5 ,cursor)) (k `(nth 6 ,cursor)) (ell `(nth 7 ,cursor))
       (pc `(caddr ,cursor)) (pos `(nth 8 ,cursor)) (limit `(nth 9 ,cursor))
       (after '(s03-sampled-hold-frame-after-pins pins frame))
       (final `(list 1 0 ,pc (len pins) ,i ,j ,k ,ell ,pos ,limit))
       (idle `(s03-iterative-engine-saved (if (equal (car (s14-progress-decode ,pc ,pos)) 11) :root :divider) ,source)))
    `(defthmd s03-a-released-short-arithmetic-slot-ends-with-the-reference-transmitter-idle
       (implies (and (s03-related-pre-head-slot-entry-p frame tail marks)
                     (true-listp pins) (acl2::tp-pins-p pins)
                     (< (len pins) (s03-saved-pre-head-slot-length ,source))
                     (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p pins ,edge ,rom ,ref))
         (not (acl2::tp-get :tx (cadddr ,after))))
       :hints (("Goal"
                :use (s03-a-related-slot-entry-cursor-is-recovered-from-its-ten-words
                      (:instance stories260k-fit03-every-released-partial-arithmetic-slot-matches-and-reaches-its-interruptible-frame
                                 ,@prior-fields (pc ,pc) (i ,i) (j ,j) (k ,k) (ell ,ell) (pos ,pos) (limit ,limit))
                      (:instance s03-either-live-arithmetic-frame-has-an-idle-reference-transmitter
                                 (frame ,after) (cursor ,final) (idle ,idle)))
                :in-theory (union-theories '(s03-related-pre-head-slot-entry-p s03-arithmetic-frame-fields-p
                                             s03-saved-pre-head-slot-length nth car-cons cdr-cons (:type-prescription len)
                                             (:e zp) (:e binary-+) (:e <) (:e equal))
                                           (theory 'minimal-theory))
                :do-not '(preprocess)
                :do-not-induct t)))))
