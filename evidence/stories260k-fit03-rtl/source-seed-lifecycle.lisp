(in-package "SV")
(include-book "source-seed-commit"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defund s03-reference-seed-clock (rst clear settings seed phase row configured running)
  (cond ((equal rst 0) '(1 0 1 0))
        ((equal clear 1) (append configured configured))
        ((equal settings 1)
         (let ((initial (acl2::ts-initial seed))) (append initial initial)))
        ((and (equal phase 9) (equal row 511)) (append configured (acl2::ts-advance running)))
        (t (append configured running))))

(local (fgl::def-fgl-thm s03-seed-contact-clock-follows-the-reference-lifecycle
  (implies (and (bitp rst) (bitp clear) (bitp settings) (unsigned-byte-p 4 phase)
                (unsigned-byte-p 9 row-upper) (unsigned-byte-p 9 row-lower)
                (or (not (equal phase 9)) (equal row-upper row-lower))
                (unsigned-byte-p 128 seed-upper) (unsigned-byte-p 128 seed-lower)
                (or (equal rst 0) (equal clear 1) (equal settings 0) (equal seed-upper seed-lower))
                (unsigned-byte-p 64 seed-lo) (unsigned-byte-p 64 seed-hi)
                (unsigned-byte-p 64 state-lo) (unsigned-byte-p 64 state-hi))
    (let ((seed (4vec seed-upper seed-lower)) (row (4vec row-upper row-lower)))
      (equal (s03-seed-clock-contact-values (list rst clear settings seed phase row seed-lo seed-hi state-lo state-hi))
             (s03-reference-seed-clock rst clear settings seed phase row (list seed-lo seed-hi) (list state-lo state-hi)))))
  :rule-classes nil))

(defthm stories260k-fit03-physical-generator-resets-rewinds-seeds-advances-and-holds
  (let* ((edge (s03-source-edge env))
         (inputs (s03-measured-paths *s03-seed-contact-input-paths* (mv-nth 1 edge)))
         (seed (4vec seed-upper seed-lower)) (row (4vec row-upper row-lower)))
    (implies (and (bitp rst) (bitp clear) (bitp settings) (unsigned-byte-p 4 phase)
                  (unsigned-byte-p 9 row-upper) (unsigned-byte-p 9 row-lower)
                  (or (not (equal phase 9)) (equal row-upper row-lower))
                  (unsigned-byte-p 128 seed-upper) (unsigned-byte-p 128 seed-lower)
                  (or (equal rst 0) (equal clear 1) (equal settings 0) (equal seed-upper seed-lower))
                  (unsigned-byte-p 64 seed-lo) (unsigned-byte-p 64 seed-hi)
                  (unsigned-byte-p 64 state-lo) (unsigned-byte-p 64 state-hi)
                  (equal inputs (list rst clear settings seed phase row seed-lo seed-hi state-lo state-hi)))
      (equal (s03-measured-paths *s03-sampler-seed-paths* (mv-nth 2 edge))
             (s03-reference-seed-clock rst clear settings seed phase row (list seed-lo seed-hi) (list state-lo state-hi)))))
  :hints (("Goal"
           :use (stories260k-fit03-post-edge-seed-and-rng-words-use-the-measured-inputs
                 s03-seed-contact-clock-follows-the-reference-lifecycle)
           :in-theory (theory 'minimal-theory)))
  :rule-classes nil)
