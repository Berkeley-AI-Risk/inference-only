(in-package "SV")
(include-book "source-seed-contact-step"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(fgl::def-fgl-thm stories260k-fit03-live-terminal-seed-equations-advance-with-an-unwritten-payload
  (implies (and (unsigned-byte-p 128 upper) (unsigned-byte-p 128 lower)
                (unsigned-byte-p 64 seed-lo) (unsigned-byte-p 64 seed-hi)
                (unsigned-byte-p 64 state-lo) (unsigned-byte-p 64 state-hi))
    (let ((advance (acl2::ts-advance (list state-lo state-hi))))
      (equal (s03-seed-clock-contact-values
              (list 1 0 0 (4vec upper lower) 9 511 seed-lo seed-hi state-lo state-hi))
             (list seed-lo seed-hi (car advance) (cadr advance)))))
  :rule-classes nil)

(defthm stories260k-fit03-source-terminal-sample-advances-the-actual-rng-words
  (let* ((edge (s03-source-edge env))
         (inputs (s03-measured-paths *s03-seed-contact-input-paths* (mv-nth 1 edge))))
    (implies (and (unsigned-byte-p 128 upper) (unsigned-byte-p 128 lower)
                  (unsigned-byte-p 64 seed-lo) (unsigned-byte-p 64 seed-hi)
                  (unsigned-byte-p 64 state-lo) (unsigned-byte-p 64 state-hi)
                  (equal inputs (list 1 0 0 (4vec upper lower) 9 511 seed-lo seed-hi state-lo state-hi)))
      (let ((advance (acl2::ts-advance (list state-lo state-hi))))
        (equal (s03-measured-paths *s03-sampler-seed-paths* (mv-nth 2 edge))
               (list seed-lo seed-hi (car advance) (cadr advance))))))
  :hints (("Goal"
           :use (stories260k-fit03-post-edge-seed-and-rng-words-use-the-measured-inputs
                 stories260k-fit03-live-terminal-seed-equations-advance-with-an-unwritten-payload)
           :in-theory (theory 'minimal-theory)))
  :rule-classes nil)
