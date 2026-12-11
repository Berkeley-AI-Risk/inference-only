(in-package "SV")
(include-book "source-trained-weight-model"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-address-ports"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-final-normalization-gain-hold"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defund s03-pre-head-trained-weight-key (pc lane column ell token)
  (case pc
    (1 (list :rom :emb 0 token lane))
    (6 (list :rom :an ell 0 lane))
    (11 (list :rom :wq ell lane column))
    (15 (list :rom :wk ell lane column))
    (19 (list :rom :wv ell lane column))
    (54 (list :rom :wo ell lane column))
    (63 (list :rom :fn ell 0 lane))
    (68 (list :rom :w1 ell lane column))
    (72 (list :rom :w3 ell lane column))
    (85 (list :rom :w2 ell lane column))
    (94 (list :rom :final 0 0 lane))
    (otherwise nil)))

(local (defthmd s03-the-weight-read-control-is-the-compiled-pre-head-port
  (s03-pre-probe-cut-p *s03-normalization-scalar-fetch-locals* *s03-normalization-scalar-fetch-inputs*
                      *s03-final-gain-read-enable-paths* *s03-final-gain-read-enable-expressions*)
  :hints (("Goal" :in-theory (union-theories '((:e s03-pre-probe-cut-p)) (theory 'minimal-theory))))))

(local (fgl::def-fgl-thm s03-the-entire-pre-head-schedule-reads-trained-weights-only-at-the-marked-fetch-age
  (implies (and (unsigned-byte-p 8 pc) (< pc 98) (unsigned-byte-p 7 age) (bitp live))
    (equal (svexlist-eval *s03-final-gain-read-enable-expressions*
                          (pairlis$ *s03-normalization-scalar-fetch-locals* (list pc age live)))
           (list (if (and (equal live 1)
                          (or (and (equal pc 1) (equal age 1))
                              (and (member-equal pc '(6 11 15 19 54 63 68 72 85 94)) (equal age 0))))
                     1 0))))
  :rule-classes nil))

(defthm stories260k-fit03-the-measured-pre-head-weight-port-is-enabled-only-at-the-actual-trained-fetch-sites
  (b* ((pre (mv-nth 1 (s03-work-edge env))))
    (implies (and (unsigned-byte-p 8 pc) (< pc 98) (unsigned-byte-p 7 age) (bitp live)
                  (equal (s03-measured-paths *s03-normalization-scalar-fetch-inputs* pre) (list pc age live)))
      (equal (car (s03-measured-paths *s03-weight-read-physical-paths* pre))
             (if (and (equal live 1)
                      (or (and (equal pc 1) (equal age 1))
                          (and (member-equal pc '(6 11 15 19 54 63 68 72 85 94)) (equal age 0))))
                 1 0))))
  :hints (("Goal"
           :use (s03-the-weight-read-control-is-the-compiled-pre-head-port
                 s03-the-entire-pre-head-schedule-reads-trained-weights-only-at-the-marked-fetch-age
                 (:instance s03-checked-pre-probe-cut-denotes-observed-values
                            (locals *s03-normalization-scalar-fetch-locals*) (inputs *s03-normalization-scalar-fetch-inputs*)
                            (outputs *s03-final-gain-read-enable-paths*) (expressions *s03-final-gain-read-enable-expressions*)))
           :in-theory (union-theories '(s03-measured-paths (:e svar) car-cons cdr-cons cons-equal)
                                      (theory 'minimal-theory))))
  :rule-classes nil)

(local (defun s03-weight-address-check-events (sites)
  (if (endp sites) nil
    (let* ((pc (car sites))
           (name (acl2::packn-pos (list 's03-weight-address-at-pc- pc) 's03-weight-address-check-events)))
      (cons `(fgl::def-fgl-thm ,name
               (let ((key (s03-pre-head-trained-weight-key ,pc lane column ell token)))
                 (implies (and (unsigned-byte-p 10 lane) (unsigned-byte-p 10 column) (unsigned-byte-p 3 ell)
                               ,(if (eql pc 1) '(unsigned-byte-p 9 token) t)
                               ,(if (eql pc 94) '(equal ell 0) t)
                               (s03-trained-weight-coordinate-p (cadr key) (nth 2 key) (nth 3 key) (nth 4 key)))
                   (equal (svex-eval ',(car (s03-pre-head-reference-address-words pc))
                                 (pairlis$ *s260-address-variables* (list ,pc lane column k ell pos token arg0)))
                          (s14-flat-address key))))
               :rule-classes nil)
            (s03-weight-address-check-events (cdr sites)))))))

(local (make-event
  (cons 'progn (s03-weight-address-check-events '(1 6 11 15 19 54 63 68 72 85 94)))))

(local (defthmd s03-a-reference-embedding-row-fits-the-nine-bit-physical-token-port
  (implies (s03-trained-weight-coordinate-p :emb 0 token lane)
    (unsigned-byte-p 9 token))
  :hints (("Goal" :in-theory (enable s03-trained-weight-coordinate-p unsigned-byte-p integer-range-p)))))

(local (defthmd s03-the-selected-weight-address-row-computes-its-trained-tensor-coordinate
  (let ((key (s03-pre-head-trained-weight-key pc lane column ell token)))
    (implies (and (member-equal pc '(1 6 11 15 19 54 63 68 72 85 94))
                  (unsigned-byte-p 10 lane) (unsigned-byte-p 10 column) (unsigned-byte-p 3 ell)
                  (implies (equal pc 94) (equal ell 0))
                  (s03-trained-weight-coordinate-p (cadr key) (nth 2 key) (nth 3 key) (nth 4 key)))
      (equal (svex-eval (car (s03-pre-head-reference-address-words pc))
                    (pairlis$ *s260-address-variables* (list pc lane column k ell pos token arg0)))
             (s14-flat-address key))))
  :hints (("Goal"
           :use (s03-a-reference-embedding-row-fits-the-nine-bit-physical-token-port
                 s03-weight-address-at-pc-1 s03-weight-address-at-pc-6 s03-weight-address-at-pc-11
                 s03-weight-address-at-pc-15 s03-weight-address-at-pc-19 s03-weight-address-at-pc-54
                 s03-weight-address-at-pc-63 s03-weight-address-at-pc-68 s03-weight-address-at-pc-72
                 s03-weight-address-at-pc-85 s03-weight-address-at-pc-94)
           :in-theory (union-theories '(s03-pre-head-trained-weight-key member-equal car-cons cdr-cons nth
                                        (:e zp) (:e binary-+) (:e equal) (:e s03-pre-head-reference-address-words))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-weight-read-address-is-the-first-checked-address-bus
  (equal (cadr (s03-measured-paths *s03-weight-read-physical-paths* pre))
         (car (s03-measured-paths (s03-pre-head-measured-address-paths) pre)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-measured-paths (:e s03-pre-head-measured-address-paths)
                                        (:e svar) car-cons cdr-cons)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-weight-address-is-the-first-evaluated-word-of-the-checked-row
  (equal (car (svexlist-eval (s03-pre-head-reference-address-words pc) bindings))
         (svex-eval (car (s03-pre-head-reference-address-words pc)) bindings))
  :hints (("Goal"
           :in-theory (union-theories '(s03-pre-head-reference-address-words svexlist-eval-of-cons car-cons)
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-a-measured-pre-head-weight-fetch-delivers-the-reference-word-at-the-selected-coordinate
  (b* ((pre (mv-nth 1 (s03-trained-work-edge prior pins)))
       (post (mv-nth 2 (s03-trained-work-edge prior pins)))
       (key (s03-pre-head-trained-weight-key pc lane column ell token))
       (value (acl2::tp-read key ram (acl2::stories260k-fixed-rom) tape)))
    (implies (and (member-equal pc '(1 6 11 15 19 54 63 68 72 85 94))
                  (unsigned-byte-p 10 lane) (unsigned-byte-p 10 column) (unsigned-byte-p 3 ell)
                  (implies (equal pc 94) (equal ell 0))
                  (equal (s03-head-contact "pc" pre) pc)
                  (equal (s03-pre-head-address-bindings pre)
                         (pairlis$ *s260-address-variables* (list pc lane column k ell pos token arg0)))
                  (equal (car (s03-measured-paths *s03-weight-read-physical-paths* pre)) 1)
                  (s03-trained-weight-coordinate-p (cadr key) (nth 2 key) (nth 3 key) (nth 4 key)))
      (and (signed-byte-p 10 value)
           (equal (cadr (s03-measured-paths *s03-weight-read-physical-paths* pre)) (s14-flat-address key))
           (equal (s03-measured-paths '(("core" . "weight_q")) post) (list (loghead 10 value))))))
  :hints (("Goal"
           :use (s03-the-selected-weight-address-row-computes-its-trained-tensor-coordinate
                 (:instance s03-the-weight-address-is-the-first-evaluated-word-of-the-checked-row
                            (bindings (s03-pre-head-address-bindings (mv-nth 1 (s03-trained-work-edge prior pins)))))
                 (:instance s03-the-weight-read-address-is-the-first-checked-address-bus
                            (pre (mv-nth 1 (s03-trained-work-edge prior pins))))
                 (:instance stories260k-fit03-the-pre-head-weight-tape-and-scratch-addresses-implement-the-checked-reference-table
                            (env (s03-source-edge-environment prior pins (s260-source-configuration))))
                 (:instance stories260k-fit03-every-trained-weight-coordinate-agrees-with-the-signed-reference-coefficient
                            (bank (cadr (s03-pre-head-trained-weight-key pc lane column ell token)))
                            (ell (nth 2 (s03-pre-head-trained-weight-key pc lane column ell token)))
                            (row (nth 3 (s03-pre-head-trained-weight-key pc lane column ell token)))
                            (col (nth 4 (s03-pre-head-trained-weight-key pc lane column ell token))))
                 stories260k-fit03-the-configured-weight-port-clocks-the-trained-coefficient-from-every-legal-address)
           :in-theory (set-difference-theories
                        (union-theories '(s03-trained-work-edge s03-pre-head-trained-weight-key svexlist-eval-of-cons
                                          member-equal nth car-cons cdr-cons
                                          (:e zp) (:e binary-+) (:e equal) (:e natp) (:e <))
                                        (theory 'minimal-theory)) '(mv-nth))
           :do-not-induct t))
  :rule-classes nil)
