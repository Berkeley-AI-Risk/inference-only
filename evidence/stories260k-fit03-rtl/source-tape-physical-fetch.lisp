(in-package "SV")
(include-book "source-tape-prefix-refinement"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defconst *s03-saved-tape-fetch-paths* '(("core" . "tape_data")))

(defund s03-saved-tape-fetch (prior)
  (car (svexlist-eval (s03-work-low-equations *s03-saved-tape-fetch-paths*) prior)))

(local (defthmd s03-the-tape-read-output-is-the-saved-source-core-input
  (and (s03-contact-saved-state-check-p *s03-saved-tape-array-path*)
       (s03-contact-saved-state-check-p *s03-saved-tape-fetch-paths*))
  :hints (("Goal" :in-theory (union-theories '((:e s03-contact-saved-state-check-p))
                                            (theory 'minimal-theory))))))

(local (defthmd s03-the-measured-ram-reads-the-saved-tape-and-latches-the-next-core-input
  (b* (((mv next pre post) (s03-trained-work-edge prior pins))
       (inputs (s03-measured-tape-primitive-inputs pre)))
    (and (equal (svex-env-lookup "ram" inputs) (s03-saved-physical-tape-array prior))
         (equal (cadr (s03-measured-paths *s03-tape-next-ports* post))
                (s03-saved-tape-fetch next))))
  :hints (("Goal"
           :use (s03-the-tape-read-output-is-the-saved-source-core-input
                 (:instance s03-a-checked-contact-projection-reads-prior-and-next-saved-state
                            (paths *s03-saved-tape-array-path*) (common (s260-source-configuration)))
                 (:instance s03-a-checked-contact-projection-reads-prior-and-next-saved-state
                            (paths *s03-saved-tape-fetch-paths*) (common (s260-source-configuration))))
           :in-theory (e/d (s03-trained-work-edge s03-measured-tape-primitive-inputs
                            s03-measured-paths s03-saved-physical-tape-array s03-saved-tape-fetch
                            svex-env-lookup-of-cons-split pairlis$)
                           (svex-env-lookup svexlist-eval s03-work-edge s03-source-edge-environment
                            s03-work-low-equations))))))

(defthm stories260k-fit03-a-configured-tape-fetch-latches-the-logical-token-into-the-physical-core-input
  (b* (((mv next pre &) (s03-trained-work-edge prior pins))
       (inputs (s03-measured-tape-primitive-inputs pre))
       (write (svex-env-lookup "we" inputs))
       (slot (svex-env-lookup "slot" inputs))
       (position (svex-env-lookup "pos" inputs)))
    (implies (and (bitp (car pins)) (bitp (cadr pins))
                  (equal (svex-env-lookup "re" inputs) 1)
                  (bitp write) (implies (equal write 1) (unsigned-byte-p 8 slot))
                  (unsigned-byte-p 7 position) (< position (len tape))
                  (s03-saved-tape-matches-logical-tape-p tape prior))
      (equal (s03-saved-tape-fetch next) (nth position tape))))
  :hints (("Goal"
           :use (s03-the-measured-ram-reads-the-saved-tape-and-latches-the-next-core-input
                 (:instance stories260k-fit03-configured-source-tape-reads-and-updates-exactly-the-addressed-words
                            (probe 0))
                 (:instance s03-saved-tape-matches-logical-tape-p-necc
                            (saved prior)
                            (probe (svex-env-lookup "pos"
                                     (s03-measured-tape-primitive-inputs (mv-nth 1 (s03-trained-work-edge prior pins)))))))
           :in-theory (union-theories '(unsigned-byte-p integer-range-p natp (:e unsigned-byte-p)
                                        (:e bitp) (:e equal))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
