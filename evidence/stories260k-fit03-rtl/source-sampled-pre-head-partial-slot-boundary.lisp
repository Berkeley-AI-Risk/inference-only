(in-package "SV")
(include-book "source-sampled-pre-head-interrupted-slot"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-slot-cursor"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-complete-slot-scan"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (source '(car frame)) (edge '(cadr frame)) (ghost '(caddr frame)) (ref '(cadddr frame))
       (cursor `(s03-pre-head-saved-cursor ,source))
       (frame-fields `((prior ,source) (edge ,edge) (ghost ,ghost) (sampled ,ref)
                       (greedy (car (cddddr frame))) (shadow (cadr (cddddr frame)))
                       (dirty (caddr (cddddr frame))) (tx-cursor (cadddr (cddddr frame)))))
       (coordinates `((pc (caddr ,cursor)) (i (nth 4 ,cursor)) (j (nth 5 ,cursor)) (k (nth 6 ,cursor))
                      (ell (nth 7 ,cursor)) (pos (nth 8 ,cursor)) (limit (nth 9 ,cursor))))
       (after '(s03-sampled-hold-frame-after-pins pins frame))
       (base `((s03-related-pre-head-slot-entry-p frame tail marks)
               (true-listp pins) (< (len pins) (s03-saved-pre-head-slot-length ,source))
               (acl2::tp-pins-p pins)
               (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p pins ,edge ,rom ,ref))))
    `(defthmd stories260k-fit03-a-short-released-slot-from-the-bundled-entry-matches-and-handles-the-first-interrupting-pin
       (implies (and ,@base)
         (and (s03-source-and-reference-clocks-agree-p pins ,source ,edge ,ghost ,rom ,ref)
              (implies (and (acl2::tp-pins-p (list pin))
                            (or (equal (car pin) 0)
                                (acl2::s03-sampled-reference-receives-clear-p (cadddr ,after))))
                (and (s03-source-and-reference-clocks-agree-p (append pins (list pin)) ,source ,edge ,ghost ,rom ,ref)
                     (s03-matched-pre-head-interruption-successor-p ,after pin)))))
       :hints (("Goal"
                :use (s03-a-related-slot-entry-cursor-is-recovered-from-its-ten-words
                      (:instance stories260k-fit03-every-released-partial-arithmetic-slot-matches-and-reaches-its-interruptible-frame
                                 ,@frame-fields ,@coordinates)
                      (:instance stories260k-fit03-a-partial-arithmetic-slot-and-its-interrupting-pin-match-to-the-parked-boundary
                                 ,@frame-fields ,@coordinates))
                :in-theory (union-theories '(s03-related-pre-head-slot-entry-p s03-arithmetic-frame-fields-p
                                             s03-saved-pre-head-slot-length nth car-cons cdr-cons
                                             (:type-prescription len) (:e zp) (:e binary-+) (:e <) (:e equal))
                                           (theory 'minimal-theory))
                :do-not '(preprocess)
                :do-not-induct t)))))
