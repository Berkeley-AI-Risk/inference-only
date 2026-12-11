(in-package "ACL2")
(include-book "reference-sampled-step-cycle"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(defund s03-sampled-reference-append-token (sampled)
  (mv-let (frame parsed-partial parsed-age)
    (ts-parse (nth 6 (tp-get :rx sampled)) (tp-get :partial sampled) (tp-get :wait sampled))
    (declare (ignore parsed-partial parsed-age))
    (let ((token (tp-token frame)))
      (and (consp frame) (not (eql (cadr frame) 3)) (eql (tp-kind frame) 0)
           (unsigned-byte-p 9 token) token))))

(local (defthmd s03-an-append-field-update-preserves-each-unrelated-field
  (equal (tp-get field (tp-set key value s))
         (if (equal field key) value (tp-get field s)))
  :hints (("Goal" :induct (put-assoc-equal key value s)
           :in-theory (enable tp-get tp-set put-assoc-equal)))))

(local (defthmd s03-completing-the-append-frame-clears-the-reference-parser
  (mv-let (frame next age-next) (ts-parse byte partial age)
    (implies (consp frame) (and (equal next nil) (equal age-next 0))))
  :hints (("Goal"
           :in-theory (union-theories '(ts-parse mv-nth car-cons cdr-cons
                                        (:e consp) (:e equal) (:e eq) (:e eql) (:e zp))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-the-released-idle-reference-append-writes-exactly-one-token-and-starts-the-acknowledgment
  (let* ((token (s03-sampled-reference-append-token sampled))
         (tape (tp-get :tape sampled))
         (rx (tp-rx (cadr pins) (tp-get :rx sampled)))
         (parsed (ts-update (list :partial nil :wait 0) (tp-set :rx rx sampled))))
    (implies (and (equal (car pins) 1) token (< (len tape) *tp-context*)
                  (not (tp-get :tx sampled)) (not (tp-get :plan sampled)) (not (tp-get :phase sampled)))
      (equal (ts-cycle pins edge rom sampled)
             (mv (tp-reply #x80 0 (tp-set :tape (append tape (list token)) parsed))
                 (list (list :write edge (list :tape (len tape)) token)) nil))))
  :hints (("Goal"
           :use ((:instance s03-completing-the-append-frame-clears-the-reference-parser
                            (byte (nth 6 (tp-get :rx sampled)))
                            (partial (tp-get :partial sampled)) (age (tp-get :wait sampled))))
           :in-theory (union-theories '(ts-cycle ts-dispatch tp-dispatch ts-update
                                        s03-sampled-reference-append-token s03-an-append-field-update-preserves-each-unrelated-field
                                        unsigned-byte-p integer-range-p car-cons cdr-cons
                                        (:e equal) (:e eql) (:e eq) (:e endp) (:e expt))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(defthmd s03-a-legal-reference-append-changes-the-tape-and-reply-without-changing-the-cache-or-generator
  (let* ((token (s03-sampled-reference-append-token sampled))
         (tape (tp-get :tape sampled))
         (next (mv-nth 0 (ts-cycle pins edge rom sampled))))
    (implies (and (equal (car pins) 1) token (< (len tape) *tp-context*)
                  (not (tp-get :tx sampled)) (not (tp-get :plan sampled)) (not (tp-get :phase sampled)))
      (and (unsigned-byte-p 9 token)
           (equal (tp-get :tape next) (append tape (list token)))
           (equal (tp-get :tx next) (list (tp-frame #x5a #x80 0) 0))
           (not (tp-get :partial next)) (equal (tp-get :wait next) 0)
           (not (tp-get :plan next)) (not (tp-get :phase next))
           (equal (tp-get :cached next) (tp-get :cached sampled))
           (equal (tp-get :ram next) (tp-get :ram sampled))
           (equal (tp-get :seed next) (tp-get :seed sampled))
           (equal (tp-get :rng next) (tp-get :rng sampled)))))
  :hints (("Goal"
           :use s03-the-released-idle-reference-append-writes-exactly-one-token-and-starts-the-acknowledgment
           :in-theory (union-theories '(s03-sampled-reference-append-token tp-reply ts-update
                                        s03-an-append-field-update-preserves-each-unrelated-field
                                        mv-nth car-cons cdr-cons (:e zp) (:e endp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
