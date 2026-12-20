(in-package "SV")

(include-book "final-rms-divider-retention"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund fq468-final-rms-lane-read-phase (prep age)
  (+ (+ 52 prep) (* 2 age)))

(local (defthm fq468-final-indexed-divider-word-is-sixteen-bits
  (unsigned-byte-p 16 (fq468-final-rms-divider-word mem lane))
  :hints (("Goal" :in-theory (enable fq468-final-rms-divider-word)))))

(defthm fq468-g50-final-the-retained-frame-and-root-supply-the-divider-operands
  (let* ((outs (fq468-outputs envs initst))
         (stored (+ 52 prep))
         (read-phase (fq468-final-rms-lane-read-phase prep age))
         (request (+ 2 read-phase))
         (word (fq468-final-rms-divider-word mem lane)))
    (implies (and (natp prep) (natp age)
                  (unsigned-byte-p 4096 mem)
                  (unsigned-byte-p 23 den) (posp den)
                  (not (equal word 32768))
                  (equal (fqdf-p 'memory-seen prep outs) mem)
                  (equal (fqdf-p 'den-seen stored outs) den)
                  (fq468-final-divider-hold-window nil (+ 26 age) prep envs outs)
                  (fq468-final-divider-hold-window t (+ 1 age) stored envs outs)
                  (fq468-final-divider-lane-read read-phase lane envs outs)
                  (fqdf-health request envs outs)
                  (fqdf-gamma request outs)
                  (equal (fqdf-p 'busy-seen request outs) 0)
                  (equal (fqdf-p 'rv-seen request outs) 0))
             (fqdf-start request lane word den envs outs)))
  :hints (("Goal"
           :use ((:instance fq468-g50-final-retains-the-stored-root-or-input-vector-until-a-lane-read
                    (rootp nil) (n (+ 26 age)) (k prep))
                 (:instance fq468-g50-final-retains-the-stored-root-or-input-vector-until-a-lane-read
                    (rootp t) (n (+ 1 age)) (k (+ 52 prep)))
                 (:instance fq468-g50-final-reads-the-indexed-input-word-for-the-divider-request
                    (k (fq468-final-rms-lane-read-phase prep age))))
           :in-theory (e/d (fq468-final-rms-lane-read-phase fq468-final-divider-lane-read fqdf-start)
                           (fqdf-p fqdf-health fqdf-gamma fq468-final-rms-divider-word
                            fq468-final-divider-hold-window fq468-outputs unsigned-byte-p))
           :do-not-induct t))
  :rule-classes nil)
