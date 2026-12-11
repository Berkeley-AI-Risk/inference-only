(in-package "SV")
(include-book "source-pre-head-exponential-reset-release"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-exponential-response-carry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-service-observer"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defun-sk s03-saved-exponential-response-is-safe-p (source)
  (forall pins
    (implies (equal (car pins) 1)
      (s03-exponential-response-safe-p (mv-nth 1 (s03-trained-work-edge source pins))))))

(local (defthmd s03-equal-exponential-response-probes-have-the-same-safety-status
  (implies (equal (s03-measured-paths *s03-physical-exp-core-paths* a)
                  (s03-measured-paths *s03-physical-exp-core-paths* b))
    (equal (s03-exponential-response-safe-p a) (s03-exponential-response-safe-p b)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-exponential-response-safe-p s03-head-contact s03-measured-paths
                                        car-cons cdr-cons cons-equal (:e endp) (:e svar))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd stories260k-fit03-an-asserted-reset-establishes-the-saved-exponential-response-invariant
  (s03-saved-exponential-response-is-safe-p (mv-nth 0 (s03-trained-work-edge prior (list 0 rx))))
  :hints (("Goal"
           :use ((:instance s03-a-real-reset-edge-establishes-an-idle-safe-exponential-response-at-next-release
                            (common (s260-source-configuration))
                            (next-pins (s03-saved-exponential-response-is-safe-p-witness
                                         (mv-nth 0 (s03-trained-work-edge prior (list 0 rx)))))))
           :in-theory (union-theories '(s03-saved-exponential-response-is-safe-p s03-trained-work-edge)
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(make-event
  (b* ((common '(s260-source-configuration))
       (env `(s03-source-edge-environment prior pin ,common))
       (pre `(mv-nth 1 (s03-work-edge ,env)))
       (post `(mv-nth 2 (s03-work-edge ,env)))
       (next '(mv-nth 0 (s03-trained-work-edge prior pin)))
       (witness `(s03-saved-exponential-response-is-safe-p-witness ,next)))
    `(progn
       (local (defthmd s03-the-current-released-post-safety-is-the-next-released-pre-safety
         (implies (and (equal (car pin) 1) (equal (car next-pin) 1))
           (equal (s03-exponential-response-safe-p (mv-nth 1 (s03-trained-work-edge ,next next-pin)))
                  (s03-exponential-response-safe-p ,post)))
         :hints (("Goal"
                  :use ((:instance s03-the-exponential-response-measured-after-an-edge-is-the-next-clock-response
                                   (pins pin) (next-pins next-pin) (common ,common))
                        (:instance s03-equal-exponential-response-probes-have-the-same-safety-status
                                   (a ,post) (b (mv-nth 1 (s03-trained-work-edge ,next next-pin)))))
                  :in-theory (union-theories '(s03-trained-work-edge) (theory 'minimal-theory))
                  :do-not-induct t))))
       (defthmd stories260k-fit03-a-released-exponential-clock-preserves-the-saved-response-invariant
         (implies (and (equal (car pin) 1)
                       (or (equal (s03-head-contact "cancel" ,pre) 1)
                           (and (equal (s03-head-contact "cancel" ,pre) 0)
                                (s03-saved-exponential-response-is-safe-p prior)
                                (or (equal (car (s03-physical-exp-input-values ,env)) 0)
                                    (and (equal (car (s03-physical-exp-input-values ,env)) 1)
                                         (unsigned-byte-p 64 (s03-head-contact "arg0" ,pre)))))))
           (s03-saved-exponential-response-is-safe-p ,next))
         :hints (("Goal"
                  :use ((:instance s03-the-current-released-post-safety-is-the-next-released-pre-safety (next-pin ,witness))
                        (:instance s03-saved-exponential-response-is-safe-p-necc (source prior) (pins pin))
                        (:instance stories260k-fit03-the-core-reset-contact-reads-the-actual-binary-service-pin
                                   (pins pin) (common ,common))
                        (:instance s03-an-asserted-reset-or-clear-clock-establishes-an-idle-safe-exponential-response (env ,env))
                        (:instance s03-a-released-no-request-clock-leaves-the-exponential-response-idle-and-safe (env ,env))
                        (:instance s03-a-released-in-range-configured-exponential-request-preserves-response-safety (pins pin)))
                  :expand ((s03-saved-exponential-response-is-safe-p ,next)
                           (s03-saved-exponential-response-is-safe-p (mv-nth 0 (s03-work-edge ,env))))
                  :in-theory (union-theories '(s03-trained-work-edge (:e bitp) (:e equal)) (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
