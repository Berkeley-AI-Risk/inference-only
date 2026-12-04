(in-package "SV")
(include-book "native-scratch-post-pins" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-scratch-word-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defun s14-scratch-pins-packed-prefix (bank n snapshot)
  (if (zp n) 0
    (let* ((i (1- n))
           (pin (nth i (nth 6 (s14-native-scratch-row bank)))))
      (4vec-concat i (s14-scratch-pins-packed-prefix bank i snapshot)
                   (svex-env-lookup pin snapshot)))))

(local
 (defthmd s14-scratch-post-prefix-packs-the-same-four-valued-response-bits
   (let* ((row (assoc-eq bank acl2::*s14-scratch-layout*))
          (post (s14-public-native-post prior 1 rx))
          (next (s14-public-native-high prior 1 rx)))
     (implies (and row (bitp rx) (natp n) (<= n (cadddr row)))
       (equal (s14-scratch-pins-packed-prefix bank n post)
              (s14-scratch-visible-word bank (caddr row) n nil 0 next))))
   :hints (("Goal"
     :induct (s14-scratch-pins-packed-prefix bank n (s14-public-native-post prior 1 rx))
     :in-theory (e/d (s14-scratch-pins-packed-prefix s14-scratch-visible-word
                       s14-scratch-visible-bitp)
                    (4vec-concat s14-scratch-registered-output-bit
                     s14-native-scratch-row s14-public-native-post s14-public-native-high)))
    ("Subgoal *1/2"
     :use ((:instance s14-every-physical-post-scratch-pin-is-its-actual-successor-response-bit
              (bit (1- n))))))))

(defthmd s14-fitted-scratch-post-snapshot-packs-the-actual-fetched-word
  (let ((row (assoc-eq bank acl2::*s14-scratch-layout*)))
    (implies (and row (bitp rx))
      (equal (s14-scratch-pins-packed-prefix bank (cadddr row) (s14-public-native-post prior 1 rx))
             (s14-scratch-fetched-word bank (s14-public-native-high prior 1 rx)))))
  :hints (("Goal"
    :use ((:instance s14-scratch-post-prefix-packs-the-same-four-valued-response-bits
             (n (cadddr (assoc-eq bank acl2::*s14-scratch-layout*)))))
    :in-theory (union-theories '(s14-scratch-fetched-word assoc-equal
          (:e natp) (:e <) (:e equal) (:e car) (:e cdr) (:e consp))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
