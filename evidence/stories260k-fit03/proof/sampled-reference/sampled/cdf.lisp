(in-package "ACL2")
(include-book "sampler" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defun ts-scan-cdf (masses prefix target row selected)
  (if (endp masses) selected
    (ts-scan-cdf (cdr masses) (+ (nfix prefix) (nfix (car masses))) target (1+ (nfix row))
                 (if (ts-cdf-cross-p prefix (nfix (car masses)) target) row selected))))

(local (defthm ts-scan-cdf-keeps-choice-after-crossing
  (implies (and (natp prefix) (natp target) (< target prefix))
           (equal (ts-scan-cdf masses prefix target row selected) selected))
  :hints (("Goal" :induct (ts-scan-cdf masses prefix target row selected)))))

(defthm ts-scanning-all-masses-returns-the-first-strict-crossing
  (implies (and (natp prefix) (natp target) (natp row)
                (<= prefix target) (< target (+ prefix (ts-total masses))))
           (equal (ts-scan-cdf masses prefix target row selected)
                  (+ row (ts-select masses (- target prefix)))))
  :hints (("Goal" :induct (ts-scan-cdf masses prefix target row selected))))
