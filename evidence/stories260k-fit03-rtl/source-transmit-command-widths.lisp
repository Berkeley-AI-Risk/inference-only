(in-package "SV")
(include-book "source-transmit-reference"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defconst *s03-response-payload-ports* '("kind" "response_token")))
(local (defconst *s03-response-payload-width-equations*
  (list (svex-call 'concat (list 8 "kind" 0)) (svex-call 'concat (list 9 "response_token" 0)))))

(local (defthmd s03-the-response-payload-ports-fit-their-declared-four-state-widths
  (s03-pre-probe-cut-p *s03-response-payload-ports* *s03-response-payload-ports*
                      *s03-response-payload-ports* *s03-response-payload-width-equations*)
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-pre-probe-cut-p)) (theory 'minimal-theory))))))

(local (defthmd s03-the-declared-payload-crops-evaluate-on-the-two-measured-words
  (equal (svexlist-eval *s03-response-payload-width-equations*
                         (pairlis$ *s03-response-payload-ports* (list kind token)))
         (list (4vec-concat 8 kind 0) (4vec-concat 9 token 0)))
  :hints (("Goal"
           :in-theory (e/d (svexlist-eval svex-eval svex-apply svex-env-lookup)
                           (4vec-concat 4vec-fix))))))

(local (defthmd s03-a-cropped-response-word-has-two-bounded-rails
  (implies (posp width)
    (let ((word (4vec-concat width value 0)))
      (and (4vec-p word)
           (unsigned-byte-p width (4vec->upper word))
           (unsigned-byte-p width (4vec->lower word)))))
  :hints (("Goal"
           :in-theory (enable 4vec-concat 4vec->upper 4vec->lower 4vec-p 4vec 2vec-p 2vec->val)))))

(local (defthmd s03-measured-transmit-command-contains-the-two-payload-ports
  (equal (s03-measured-paths *s03-response-payload-ports* pre)
         (list (caddr (s03-transmit-command pre)) (cadddr (s03-transmit-command pre))))
  :hints (("Goal"
           :in-theory (e/d (s03-measured-paths s03-transmit-command) (svex-env-lookup))))))

(defthmd s03-the-unused-physical-reply-payload-still-has-its-declared-widths
  (let ((cmd (s03-transmit-command (mv-nth 1 (s03-work-edge env)))))
    (and (4vec-p (caddr cmd)) (4vec-p (cadddr cmd))
         (unsigned-byte-p 8 (4vec->upper (caddr cmd)))
         (unsigned-byte-p 8 (4vec->lower (caddr cmd)))
         (unsigned-byte-p 9 (4vec->upper (cadddr cmd)))
         (unsigned-byte-p 9 (4vec->lower (cadddr cmd)))))
  :hints (("Goal"
           :use (s03-the-response-payload-ports-fit-their-declared-four-state-widths
                 (:instance s03-checked-pre-probe-cut-denotes-observed-values
                            (locals *s03-response-payload-ports*) (inputs *s03-response-payload-ports*)
                            (outputs *s03-response-payload-ports*) (expressions *s03-response-payload-width-equations*))
                 (:instance s03-the-declared-payload-crops-evaluate-on-the-two-measured-words
                            (kind (caddr (s03-transmit-command (mv-nth 1 (s03-work-edge env)))))
                            (token (cadddr (s03-transmit-command (mv-nth 1 (s03-work-edge env))))))
                 (:instance s03-a-cropped-response-word-has-two-bounded-rails
                            (width 8) (value (caddr (s03-transmit-command (mv-nth 1 (s03-work-edge env))))))
                 (:instance s03-a-cropped-response-word-has-two-bounded-rails
                            (width 9) (value (cadddr (s03-transmit-command (mv-nth 1 (s03-work-edge env)))))))
           :in-theory (union-theories '(s03-measured-transmit-command-contains-the-two-payload-ports
                                        cons-equal (:e posp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(local (defthmd s03-measuring-the-transmit-command-gives-the-complete-four-word-list
  (equal (s03-transmit-command pre)
         (list (car (s03-transmit-command pre)) (cadr (s03-transmit-command pre))
               (caddr (s03-transmit-command pre)) (cadddr (s03-transmit-command pre))))
  :hints (("Goal"
           :in-theory (e/d (s03-transmit-command s03-measured-paths car-cons cdr-cons)
                           (svex-env-lookup))))))

(defthmd s03-a-released-physical-clock-with-respond-low-has-a-valid-quiet-transmit-command
  (let ((cmd (s03-transmit-command (mv-nth 1 (s03-work-edge env)))))
    (implies (and (equal (car cmd) 1) (equal (cadr cmd) 0))
      (s03-quiet-transmit-command-p cmd)))
  :hints (("Goal"
           :use (s03-the-unused-physical-reply-payload-still-has-its-declared-widths
                 (:instance s03-measuring-the-transmit-command-gives-the-complete-four-word-list
                            (pre (mv-nth 1 (s03-work-edge env)))))
           :in-theory (union-theories '(s03-quiet-transmit-command-p (:e equal)) (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
