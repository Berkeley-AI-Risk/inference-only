(in-package "SV")
(include-book "sampler-scan"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "sampler-image"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defun s03-sampler-packed-mass (address)
  (loghead 31 (logtail (* 32 (- 4095 (nfix address))) acl2::*s03-packed-sampling-image*)))

(defun s03-read-sampler-rom (start count)
  (if (zp count) nil
    (cons (s03-sampler-packed-mass start)
          (s03-read-sampler-rom (1+ (nfix start)) (1- count)))))

(defthmd s03-sampler-packed-image-reads-the-table
  (equal (s03-read-sampler-rom 0 4096) acl2::*s03-source-sampling-image*))

(local (defun s03-rom-readback-induct (index start count)
  (if (or (zp index) (zp count)) (list start index count)
    (s03-rom-readback-induct (1- index) (1+ (nfix start)) (1- count)))))

(local (defthmd s03-nth-of-sampler-rom-readback
  (implies (and (natp index) (natp start) (natp count) (< index count))
           (equal (nth index (s03-read-sampler-rom start count))
                  (s03-sampler-packed-mass (+ start index))))
  :hints (("Goal" :induct (s03-rom-readback-induct index start count)
           :expand ((s03-read-sampler-rom start count))
           :in-theory (disable s03-sampler-packed-mass)))))

(defthm stories260k-fit03-source-packed-sampler-rom-has-the-authenticated-entry
  (implies (unsigned-byte-p 12 address)
           (equal (s03-sampler-packed-mass address)
                  (nth address acl2::*s03-source-sampling-image*)))
  :hints (("Goal"
           :use (s03-sampler-packed-image-reads-the-table
                 (:instance s03-nth-of-sampler-rom-readback (start 0) (count 4096) (index address)))
           :in-theory (e/d (unsigned-byte-p integer-range-p)
                           (s03-sampler-packed-mass s03-read-sampler-rom))))
  :rule-classes nil)

(defconst *s03-mass-lookup-equations*
  (s03-sampler-rising-equations '("mass" "phase")))

(fgl::def-fgl-thm stories260k-fit03-source-sampler-lookup-and-cutoff
  (implies (unsigned-byte-p 40 difference)
    (let* ((env (acons "exp_rom" acl2::*s03-packed-sampling-image*
                      (s03-live-sampler-env 3 (list (cons "difference" difference)))))
           (address (ash difference -8))
           (result (if (< address 4096) (s03-sampler-packed-mass address) 0)))
      (equal (svexlist-eval *s03-mass-lookup-equations* env) (list result 4))))
  :rule-classes nil)
