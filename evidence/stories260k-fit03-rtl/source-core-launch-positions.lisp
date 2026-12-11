(in-package "SV")
(include-book "source-core-launch"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defconst *s03-launch-position-inputs* '("cached" "length"))
(defconst *s03-launch-position-outputs* '(("core" . "first_pos") ("core" . "last_pos")))
(defconst *s03-launch-position-expressions* '((concat 7 "cached" 0) (concat 7 (b- (concat 8 "length" 0) 1) 0)))

(local (defthmd s03-the-service-positions-are-the-physical-length-and-cache-connection
  (s03-pre-probe-cut-p *s03-launch-position-inputs* *s03-launch-position-inputs*
                       *s03-launch-position-outputs* *s03-launch-position-expressions*)
  :hints (("Goal" :in-theory (union-theories '((:e s03-pre-probe-cut-p)) (theory 'minimal-theory))))))

(local (fgl::def-fgl-thm s03-the-released-core-position-bounds-are-cached-and-length-minus-one
  (implies (and (unsigned-byte-p 7 cached) (unsigned-byte-p 8 length)
                (< 0 length) (<= length 128))
    (equal (svexlist-eval *s03-launch-position-expressions* (pairlis$ *s03-launch-position-inputs* (list cached length)))
           (list cached (1- length))))
  :rule-classes nil))

(defthmd s03-physical-launch-positions-read-the-cached-prefix-and-the-last-occupied-tape-position
  (let ((pre (mv-nth 1 (s03-work-edge env))))
    (implies (and (equal (s03-measured-paths *s03-launch-position-inputs* pre) (list cached length))
                  (unsigned-byte-p 7 cached) (unsigned-byte-p 8 length) (< 0 length) (<= length 128))
      (equal (s03-measured-paths *s03-launch-position-outputs* pre)
             (list cached (1- length)))))
  :hints (("Goal"
           :use (s03-the-service-positions-are-the-physical-length-and-cache-connection
                 s03-the-released-core-position-bounds-are-cached-and-length-minus-one
                 (:instance s03-checked-pre-probe-cut-denotes-observed-values
                            (locals *s03-launch-position-inputs*) (inputs *s03-launch-position-inputs*)
                            (outputs *s03-launch-position-outputs*) (expressions *s03-launch-position-expressions*)))
           :in-theory (theory 'minimal-theory))))

(defthm stories260k-fit03-the-source-core-launch-starts-at-the-cached-count-and-stops-at-the-last-tape-position
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pins common))))
    (implies (and (s03-idle-core-accepts-the-measured-launch-p pre)
                  (equal (s03-measured-paths *s03-launch-position-inputs* pre) (list cached length))
                  (unsigned-byte-p 7 cached) (unsigned-byte-p 8 length)
                  (< cached length) (<= length 128))
      (equal (s03-physical-core-launch-cursor next) (list 1 0 0 0 0 0 cached (1- length) 0))))
  :hints (("Goal"
           :use ((:instance s03-physical-launch-positions-read-the-cached-prefix-and-the-last-occupied-tape-position
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance stories260k-fit03-an-idle-source-core-accepts-a-measured-launch-with-its-first-and-last-tape-positions
                            (first cached) (lastp (1- length))))
           :in-theory (union-theories '(s03-measured-paths unsigned-byte-p integer-range-p
                                        (:e svar) (:e expt) cons-equal car-cons cdr-cons)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
