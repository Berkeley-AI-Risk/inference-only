(in-package "SV")
(include-book "source-core-launch"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-fault-carry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "controller/controller" :dir :fit14-source-library
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defconst *s03-pre-head-saved-cursor-paths* (s260-child-paths '("core") (strip-cars *s14-cursor-fields*)))

(defund s03-pre-head-saved-cursor (prior)
  (svexlist-eval (s03-work-low-equations *s03-pre-head-saved-cursor-paths*) prior))

(defund s03-cursor-in-launch-field-order (cursor)
  (b* (((list busy & pc age i j k ell pos limit) cursor))
    (list busy pc age i j k pos limit ell)))

(defund s03-cursor-in-reference-field-order (launch-cursor fault)
  (b* (((list busy pc age i j k pos limit ell) launch-cursor))
    (list busy fault pc age i j k ell pos limit)))

(defthmd s03-the-launch-fields-and-fault-reconstruct-the-ten-word-working-cursor
  (implies (and (true-listp cursor) (equal (len cursor) 10))
    (equal (s03-cursor-in-reference-field-order
            (s03-cursor-in-launch-field-order cursor) (nth 1 cursor))
           cursor))
  :hints (("Goal"
           :in-theory (enable s03-cursor-in-reference-field-order s03-cursor-in-launch-field-order len true-listp nth))))

(local (defthmd s03-the-ten-working-cursor-ports-are-saved-state-projections
  (s03-contact-saved-state-check-p *s03-pre-head-saved-cursor-paths*)
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-contact-saved-state-check-p))
                                      (theory 'minimal-theory))))))

(defthmd s03-the-full-core-cursor-ports-read-the-saved-state-before-and-after-the-edge
  (b* (((mv next pre post) (s03-work-edge (s03-source-edge-environment prior pins common))))
    (and (equal (s03-measured-paths *s03-pre-head-saved-cursor-paths* pre)
                (s03-pre-head-saved-cursor prior))
         (equal (s03-measured-paths *s03-pre-head-saved-cursor-paths* post)
                (s03-pre-head-saved-cursor next))))
  :hints (("Goal"
           :use (s03-the-ten-working-cursor-ports-are-saved-state-projections
                 (:instance s03-a-checked-contact-projection-reads-prior-and-next-saved-state
                            (paths *s03-pre-head-saved-cursor-paths*)))
           :in-theory (union-theories '(s03-pre-head-saved-cursor)
                                      (theory 'minimal-theory)))))

(defthmd s03-the-saved-working-cursor-projects-to-the-existing-launch-and-fault-words
  (and (equal (s03-physical-core-launch-cursor prior)
              (s03-cursor-in-launch-field-order (s03-pre-head-saved-cursor prior)))
       (equal (s03-core-saved-fault prior) (nth 1 (s03-pre-head-saved-cursor prior)))
       (equal (len (s03-pre-head-saved-cursor prior)) 10)
       (true-listp (s03-pre-head-saved-cursor prior)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-physical-core-launch-cursor s03-pre-head-saved-cursor
                                        s03-core-saved-fault s03-cursor-in-launch-field-order
                                        (:e s03-work-low-equations) svexlist-eval-of-cons svexlist-eval-nil
                                        nth len true-listp car-cons cdr-cons (:e zp) (:e binary-+)
                                        (:e cons) (:e equal) (:e consp))
                                      (theory 'minimal-theory)))))

(local (defthmd s03-the-existing-launch-cursor-cut-is-exact-on-the-configured-edge
  (and (s03-post-probe-cut-p *s03-core-launch-keys* *s03-core-launch-inputs*
                            *s03-launch-cursor-paths* *s03-launch-cursor-equations*)
       (s03-contact-saved-state-check-p *s03-launch-cursor-paths*))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-post-probe-cut-p) (:e s03-contact-saved-state-check-p))
                                      (theory 'minimal-theory))))))

(defthmd s03-the-source-launch-projection-of-each-successor-is-the-actual-observed-controller-step
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv next pre &) (s03-work-edge env)))
    (equal (s03-physical-core-launch-cursor next)
           (svexlist-eval *s03-launch-cursor-equations* (s03-core-launch-cut pre))))
  :hints (("Goal"
           :use (s03-the-existing-launch-cursor-cut-is-exact-on-the-configured-edge
                 (:instance s03-a-checked-contact-projection-reads-prior-and-next-saved-state
                            (paths *s03-launch-cursor-paths*))
                 (:instance s03-checked-post-probe-cut-evaluates-the-observed-inputs-on-the-actual-clock
                            (env (s03-source-edge-environment prior pins common))
                            (locals *s03-core-launch-keys*) (inputs *s03-core-launch-inputs*)
                            (outputs *s03-launch-cursor-paths*) (expressions *s03-launch-cursor-equations*)))
           :in-theory (union-theories '(s03-physical-core-launch-cursor s03-core-launch-cut)
                                      (theory 'minimal-theory)))))

(defthm stories260k-fit03-an-accepted-launch-saves-the-full-working-cursor-at-the-requested-tape-prefix
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv next pre &) (s03-work-edge env)))
    (implies (and (s03-idle-core-accepts-the-measured-launch-p pre)
                  (equal (s03-core-saved-fault prior) 0)
                  (equal (svex-env-lookup (make-svar :name '("core" . "first_pos")) pre) first)
                  (equal (svex-env-lookup (make-svar :name '("core" . "last_pos")) pre) lastp)
                  (unsigned-byte-p 7 first) (unsigned-byte-p 7 lastp))
      (equal (s03-pre-head-saved-cursor next) (list 1 0 0 0 0 0 0 0 first lastp))))
  :hints (("Goal"
           :use (stories260k-fit03-an-idle-source-core-accepts-a-measured-launch-with-its-first-and-last-tape-positions
                 stories260k-fit03-the-saved-core-fault-holds-on-released-edges-with-quiet-fault-checks
                 (:instance s03-the-saved-working-cursor-projects-to-the-existing-launch-and-fault-words
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance s03-the-launch-fields-and-fault-reconstruct-the-ten-word-working-cursor
                            (cursor (s03-pre-head-saved-cursor
                                     (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior pins common)))))))
           :in-theory (e/d (s03-idle-core-accepts-the-measured-launch-p s03-cursor-in-reference-field-order
                            s03-head-contact s03-measured-paths)
                           (s03-work-edge s03-pre-head-saved-cursor s03-core-saved-fault
                            s03-physical-core-launch-cursor s03-source-edge-environment
                            s03-cursor-in-launch-field-order))))
  :rule-classes nil)
