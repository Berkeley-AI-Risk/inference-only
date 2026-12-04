(in-package "SV")
(include-book "snapshot-fields" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (defthm s14-snapshot-eval-pairlis
 (implies (and (svarlist-p keys) (equal (len keys) (len vals)))
   (equal (svex-alist-eval (pairlis$ keys vals) env) (pairlis$ keys (svexlist-eval vals env))))
 :hints (("Goal" :induct (pairlis$ keys vals) :in-theory (enable svarlist-p svex-alist-eval svexlist-eval pairlis$)))))
(local (defthm s14-snapshot-eval-take
 (implies (and (natp n) (<= n (len terms)))
   (equal (svexlist-eval (take n terms) env) (take n (svexlist-eval terms env))))
 :hints (("Goal" :induct (take n terms) :in-theory (enable take svexlist-eval)))))
(local (defthm s14-snapshot-substitution-length
 (equal (len (svexlist-subst xs al)) (len xs))
 :hints (("Goal" :induct (len xs) :in-theory (enable svexlist-subst)))))
(local (defthm s14-snapshot-eval-nth
 (implies (and (natp n) (< n (len terms)))
   (equal (svex-eval (nth n terms) env) (nth n (svexlist-eval terms env))))
 :hints (("Goal" :induct (nth n terms) :in-theory (enable nth svexlist-eval)))))
(local (defthm s14-snapshot-eval-tape-args
 (implies (<= 16 (len p)) (equal (svex-alist-eval (s14-snapshot-ordered-tape-args p) env)
                                 (s14-snapshot-ordered-tape-args (svexlist-eval p env))))
 :hints (("Goal" :in-theory (union-theories '(s14-snapshot-ordered-tape-args s14-snapshot-eval-pairlis s14-snapshot-eval-take
  acl2::len-of-take (:e nfix) (:e natp) (:e svarlist-p) (:e len) (:e equal) (:e <)) (theory 'minimal-theory))))))
(local (defthm s14-snapshot-eval-core-args
 (implies (<= 22 (len p)) (equal (svex-alist-eval (s14-snapshot-ordered-core-args p port) env)
                                 (s14-snapshot-ordered-core-args (svexlist-eval p env) (svex-eval port env))))
 :hints (("Goal" :in-theory (e/d (s14-snapshot-ordered-core-args svexlist-eval svex-alist-eval)
                              (svex-eval nth))))))
(defun s14-snapshot-unreduced-three-controls (p)
 (let* ((tape (svexlist-eval (take 4 *s14-tape-gate-expressions*) (s14-snapshot-ordered-tape-args p)))
        (core (svex-eval *s14-all-live-lane-expression* (s14-snapshot-ordered-core-args p (nth 3 tape)))))
  (list core (nth 1 tape) (nth 0 tape))))
(local (defthm s14-snapshot-22-fields-established (equal (len (s14-snapshot-field-equations)) 22)))
(defthmd s14-snapshot-three-control-terms-evaluate-on-the-original-field-values
 (equal (svexlist-eval (s14-snapshot-reference-control-terms) env)
        (s14-snapshot-unreduced-three-controls (s14-snapshot-board-fields env)))
 :hints (("Goal" :in-theory (union-theories
  '(s14-snapshot-reference-control-terms s14-snapshot-unreduced-three-controls s14-snapshot-board-fields
    svex-eval-of-svex-subst svexlist-eval-of-svexlist-subst svexlist-rewrite-top-correct
    s14-snapshot-eval-core-args s14-snapshot-eval-tape-args s14-snapshot-22-fields-established
    s14-snapshot-eval-nth svexlist-eval s14-snapshot-substitution-length acl2::len-of-take car-cons cdr-cons
    (:e len) (:e svex-kind) (:e natp) (:e <) (:e equal) (:e nfix)) (theory 'minimal-theory))
  :do-not-induct t)))
(defun s14-snapshot-tape-from-p (p) (s14-tape-native-pins (nth 0 p) (nth 1 p) (nth 2 p) (nth 3 p) (nth 4 p) (nth 5 p) (nth 6 p) (nth 7 p) (nth 8 p) (nth 9 p) (nth 10 p) (nth 11 p) (nth 12 p) (nth 13 p) (nth 14 p) (nth 15 p)))
(defun s14-snapshot-core-from-p (p) (s14-core-word-row-enables (nth 11 p) (nth 12 p) (nth 16 p) (nth 13 p) (nth 17 p) (nth 18 p) (nth 19 p) (nth 20 p) (nth 21 p) (nth 9 p) (nth 10 p) (nth 7 p) (nth 3 (s14-snapshot-tape-from-p p))))
(defun s14-snapshot-public-numeric-mask (p) (s14-all-native-storage-row-strobes (nth 0 p) (nth 1 p) (nth 2 p) (nth 3 p) (nth 4 p) (nth 5 p) (nth 6 p) (nth 7 p) (nth 8 p) (nth 9 p) (nth 10 p) (nth 11 p) (nth 12 p) (nth 13 p) (nth 14 p) (nth 15 p) (nth 16 p) (nth 17 p) (nth 18 p) (nth 19 p) (nth 20 p) (nth 21 p)))
(local (defthm s14-snapshot-explicit-first-sixteen (equal (take 16 p) (list (nth 0 p) (nth 1 p) (nth 2 p) (nth 3 p) (nth 4 p) (nth 5 p) (nth 6 p) (nth 7 p) (nth 8 p) (nth 9 p) (nth 10 p) (nth 11 p) (nth 12 p) (nth 13 p) (nth 14 p) (nth 15 p)))
 :hints (("Goal" :expand ((:with acl2::take-as-append-and-nth (take 0 p)) (:with acl2::take-as-append-and-nth (take 1 p)) (:with acl2::take-as-append-and-nth (take 2 p)) (:with acl2::take-as-append-and-nth (take 3 p)) (:with acl2::take-as-append-and-nth (take 4 p)) (:with acl2::take-as-append-and-nth (take 5 p)) (:with acl2::take-as-append-and-nth (take 6 p)) (:with acl2::take-as-append-and-nth (take 7 p)) (:with acl2::take-as-append-and-nth (take 8 p)) (:with acl2::take-as-append-and-nth (take 9 p)) (:with acl2::take-as-append-and-nth (take 10 p)) (:with acl2::take-as-append-and-nth (take 11 p)) (:with acl2::take-as-append-and-nth (take 12 p)) (:with acl2::take-as-append-and-nth (take 13 p)) (:with acl2::take-as-append-and-nth (take 14 p)) (:with acl2::take-as-append-and-nth (take 15 p)) (:with acl2::take-as-append-and-nth (take 16 p))) :in-theory (union-theories '(binary-append car-cons cdr-cons (:e equal) (:e binary-+) (:e zp) (:e consp) (:e car) (:e cdr)) (theory 'minimal-theory))))))
(local (include-book "std/lists/nth" :dir :system))
(local (defthm s14-snapshot-first-returned-control (implies (and (natp i) (< i 4))
  (equal (nth i (take 4 x)) (nth i x)))
 :hints (("Goal" :in-theory (enable acl2::nth-of-take)))))
(defthmd s14-snapshot-regional-components-are-the-original-public-functions
 (equal (s14-snapshot-unreduced-three-controls p)
  (list (s14-snapshot-core-from-p p) (nth 1 (s14-snapshot-tape-from-p p)) (nth 0 (s14-snapshot-tape-from-p p))))
 :hints (("Goal" :in-theory (union-theories '(s14-snapshot-unreduced-three-controls s14-snapshot-core-from-p
    s14-snapshot-tape-from-p s14-snapshot-ordered-tape-args s14-snapshot-ordered-core-args s14-tape-native-pins
    s14-core-word-row-enables s14-snapshot-eval-take s14-snapshot-explicit-first-sixteen
    s14-snapshot-first-returned-control car-cons cdr-cons (:e len) (:e natp) (:e <) (:e equal) (:e nfix))
    (theory 'minimal-theory)) :do-not-induct t)))
(defun s14-snapshot-numeric-operating-domain (idx op lo hi crc valid byte rst sending busy fault pc age i length winner ell j pos weight arg other)
 (and (s14-tape-public-domain) (unsigned-byte-p 3 ell) (< ell 5) (unsigned-byte-p 8 j) (unsigned-byte-p 7 pos)
      (unsigned-byte-p 18 weight) (unsigned-byte-p 64 arg) (unsigned-byte-p 549 other)
      (implies (member-equal pc '(38 39)) (< i 32)) (implies (member-equal pc '(43 51)) (and (< i 8) (<= j pos)))))
(defun s14-snapshot-legal-public-fields (p) (s14-snapshot-numeric-operating-domain (nth 0 p) (nth 1 p) (nth 2 p) (nth 3 p) (nth 4 p) (nth 5 p) (nth 6 p) (nth 7 p) (nth 8 p) (nth 9 p) (nth 10 p) (nth 11 p) (nth 12 p) (nth 13 p) (nth 14 p) (nth 15 p) (nth 16 p) (nth 17 p) (nth 18 p) (nth 19 p) (nth 20 p) (nth 21 p)))
(local (defthm s14-snapshot-reference-tape-controls-binary
 (and (bitp (nth 0 (s14-tape-public-control idx op lo hi crc valid byte rst sending busy fault pc age i length winner)))
      (bitp (nth 1 (s14-tape-public-control idx op lo hi crc valid byte rst sending busy fault pc age i length winner)))
      (bitp (nth 3 (s14-tape-public-control idx op lo hi crc valid byte rst sending busy fault pc age i length winner))))
 :hints (("Goal" :in-theory (enable s14-tape-public-control bitp)))))
(local (defthmd s14-snapshot-tape-operand-strobes-are-binary
 (implies (s14-tape-public-domain)
  (and (bitp (nth 0 (s14-tape-native-pins idx op lo hi crc valid byte rst sending busy fault pc age i length winner))) (bitp (nth 1 (s14-tape-native-pins idx op lo hi crc valid byte rst sending busy fault pc age i length winner)))
       (bitp (nth 3 (s14-tape-native-pins idx op lo hi crc valid byte rst sending busy fault pc age i length winner)))))
 :hints (("Goal" :use s14-fitted-tape-command-and-finish-pins
     :in-theory (union-theories '(s14-snapshot-reference-tape-controls-binary) (theory 'minimal-theory))))))
(local (defthm s14-snapshot-expected-strobes-natural
 (natp (s14-expected-word-row-enable-pairs rows insn age ell weight arg))
 :hints (("Goal" :induct (len rows) :in-theory (enable s14-expected-word-row-enable-pairs)))
 :rule-classes :type-prescription))
(local (defthmd s14-snapshot-numerical-admitted-core-and-tape
 (implies (s14-snapshot-numeric-operating-domain idx op lo hi crc valid byte rst sending busy fault pc age i length winner ell j pos weight arg other)
   (let* ((ports (s14-tape-native-pins idx op lo hi crc valid byte rst sending busy fault pc age i length winner))
       (core (s14-core-word-row-enables pc age ell i j pos weight arg other busy fault rst (nth 3 ports))))
    (and (natp core) (bitp (nth 0 ports)) (bitp (nth 1 ports)))))
 :hints (("Goal" :use (s14-snapshot-tape-operand-strobes-are-binary
     (:instance s14-all-92-native-core-word-port-strobes-refine-every-m1-instruction
        (permit (nth 3 (s14-tape-native-pins idx op lo hi crc valid byte rst sending busy fault pc age i length winner)))))
    :in-theory (e/d (s14-snapshot-numeric-operating-domain s14-live-lane-domain s14-complete-core-lane-enables-refine)
      (s14-core-word-row-enables s14-tape-native-pins s14-expected-word-row-enable-pairs nth))))))
(local (defthmd s14-snapshot-input-domain-authenticates-numeric-regions
 (implies (s14-snapshot-legal-public-fields p)
  (and (natp (s14-snapshot-core-from-p p)) (bitp (nth 0 (s14-snapshot-tape-from-p p)))
       (bitp (nth 1 (s14-snapshot-tape-from-p p)))))
 :hints (("Goal" :use ((:instance s14-snapshot-numerical-admitted-core-and-tape (idx (nth 0 p)) (op (nth 1 p)) (lo (nth 2 p)) (hi (nth 3 p)) (crc (nth 4 p)) (valid (nth 5 p)) (byte (nth 6 p)) (rst (nth 7 p)) (sending (nth 8 p)) (busy (nth 9 p)) (fault (nth 10 p)) (pc (nth 11 p)) (age (nth 12 p)) (i (nth 13 p)) (length (nth 14 p)) (winner (nth 15 p)) (ell (nth 16 p)) (j (nth 17 p)) (pos (nth 18 p)) (weight (nth 19 p)) (arg (nth 20 p)) (other (nth 21 p))))
  :in-theory (union-theories '(s14-snapshot-legal-public-fields s14-snapshot-tape-from-p s14-snapshot-core-from-p)
     (theory 'minimal-theory)))) ))
(local (defthmd s14-snapshot-classify-known-packed-controls
 (implies (and (natp core) (bitp read) (bitp write))
  (equal (s14-snapshot-classify-strobes (s14-snapshot-packed-controls core read write))
         (logapp 92 core (logapp 1 read write))))
 :hints (("Goal" :in-theory (enable s14-snapshot-classify-strobes s14-snapshot-packed-controls 4vec-concat 4vec->upper 4vec->lower 4vec 2vec-p natp bitp)))))
(local (defthm s14-snapshot-three-model-terms-have-length-three
 (equal (len (s14-snapshot-reference-control-terms)) 3)))
(local (defthm s14-snapshot-first-three-svex-evaluations
 (implies (equal (len terms) 3)
  (and (equal (svex-eval (car terms) env) (car (svexlist-eval terms env)))
       (equal (svex-eval (cadr terms) env) (cadr (svexlist-eval terms env)))
       (equal (svex-eval (caddr terms) env) (caddr (svexlist-eval terms env)))))
 :hints (("Goal" :expand ((svexlist-eval terms env) (svexlist-eval (cdr terms) env)
       (svexlist-eval (cddr terms) env)) :in-theory (enable len)))))
(defun s14-snapshot-pack-control-term (a b c)
 (svex-call 'concat (list 92 a (svex-call 'concat (list 1 b c)))))
(local (defthm s14-snapshot-eval-three-packed-terms
 (equal (svex-eval (s14-snapshot-pack-control-term a b c) env)
        (s14-snapshot-packed-controls (svex-eval a env) (svex-eval b env) (svex-eval c env)))
 :hints (("Goal" :in-theory (e/d (s14-snapshot-pack-control-term svex-eval svexlist-eval svex-apply s14-snapshot-packed-controls)
                                    (4vec-concat))))))
(local (defthmd s14-snapshot-tape-and-core-functions-evaluate-at-board-fields
 (let* ((p (s14-snapshot-board-fields env)) (tape (s14-snapshot-tape-from-p p)))
  (equal (svexlist-eval (s14-snapshot-reference-control-terms) env)
         (list (s14-snapshot-core-from-p p) (nth 1 tape) (nth 0 tape))))
 :hints (("Goal" :use (s14-snapshot-three-control-terms-evaluate-on-the-original-field-values
   (:instance s14-snapshot-regional-components-are-the-original-public-functions (p (s14-snapshot-board-fields env))))
   :in-theory (theory 'minimal-theory)))))
(defthmd s14-snapshot-reference-mask-evaluates-to-the-three-public-results
 (let* ((p (s14-snapshot-board-fields env)) (tape (s14-snapshot-tape-from-p p)))
  (equal (svex-eval (s14-snapshot-reference-mask-expression) env)
         (s14-snapshot-packed-controls (s14-snapshot-core-from-p p) (nth 1 tape) (nth 0 tape))))
 :hints (("Goal" :use ((:instance s14-snapshot-eval-three-packed-terms
           (a (car (s14-snapshot-reference-control-terms))) (b (cadr (s14-snapshot-reference-control-terms)))
           (c (caddr (s14-snapshot-reference-control-terms)))))
   :in-theory (union-theories '(s14-snapshot-reference-mask-expression s14-snapshot-pack-control-term
      s14-snapshot-first-three-svex-evaluations s14-snapshot-three-model-terms-have-length-three
      s14-snapshot-tape-and-core-functions-evaluate-at-board-fields car-cons cdr-cons)
     (theory 'minimal-theory)) :do-not-induct t)))
(local (defthm s14-snapshot-raw-numeric-mask-names
 (equal (s14-snapshot-public-numeric-mask p)
       (logapp 92 (s14-snapshot-core-from-p p) (logapp 1 (nth 1 (s14-snapshot-tape-from-p p)) (nth 0 (s14-snapshot-tape-from-p p)))))
 :hints (("Goal" :in-theory (union-theories '(s14-snapshot-public-numeric-mask s14-snapshot-core-from-p
      s14-snapshot-tape-from-p s14-all-native-storage-row-strobes s14-public-tape-enable-pair) (theory 'minimal-theory))))))
(defthmd s14-every-legal-94-bit-half-clock-sample-is-the-original-m1-regional-function
 (let* ((env (s14-snapshot-state-env prior rst rx)) (p (s14-snapshot-board-fields env)))
   (implies (and (svex-env-boolmasks-ok env (s14-snapshot-required-protocol-inputs))
                 (s14-snapshot-legal-public-fields p))
      (equal (s14-sampled-storage-strobes (s14-native-strobe-catalog) (mv-nth 1 (s14-native-half-clock prior 0 rst rx nil)))
             (s14-snapshot-public-numeric-mask p))))
 :hints (("Goal" :use (s14-all-94-actual-low-clock-enables-equal-the-authenticated-physical-region
     (:instance s14-snapshot-reference-mask-evaluates-to-the-three-public-results (env (s14-snapshot-state-env prior rst rx)))
     (:instance s14-snapshot-input-domain-authenticates-numeric-regions (p (s14-snapshot-board-fields (s14-snapshot-state-env prior rst rx)))))
  :in-theory (union-theories '(s14-snapshot-classify-known-packed-controls s14-snapshot-raw-numeric-mask-names)
                             (theory 'minimal-theory)) :do-not-induct t)))
