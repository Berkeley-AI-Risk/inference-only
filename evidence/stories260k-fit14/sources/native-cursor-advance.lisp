(in-package "SV")
(include-book "native-cursor-words" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "cursor-refinement" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(defun m5d-vg-cursor-view (env)
 (s14-public-read-fields *m5d-vg-cursor-fields* env))
(local (defthmd m5d-vg-old-terms-agree
 (equal (svexlist-eval (m5d-vg-prior-terms rows) env) (s14-public-read-fields rows env))
 :hints (("Goal" :induct (m5d-vg-prior-terms rows)
   :in-theory (e/d (m5d-vg-prior-terms s14-public-read-fields svexlist-eval) (s14-public-previous-term))))))
(local (defthmd m5d-vg-limited-projection
 (implies (member-equal width '(1 3 7 8 9))
   (equal (svex-eval (s14-public-limit-term width rhs) env)
          (4vec-concat width (svex-eval rhs env) 0)))
 :hints (("Goal" :in-theory (enable s14-public-limit-term svex-eval svexlist-eval svex-apply)))))
(local (defthmd m5d-vg-svar-projection
 (equal (svex-eval (svex-var name) env) (svex-env-lookup name env))
 :hints (("Goal" :in-theory (enable svex-eval)))))
(local (defthmd m5d-vg-next-field-is-native-half-clock
 (implies (and (bitp rst) (bitp rx) (member-equal (caddr row) '(1 3 7 8 9)))
   (equal (svex-eval (s14-public-previous-term row) (s14-public-native-high prior rst rx))
          (svex-eval (s14-public-risen-term row) (s14-public-native-base rst rx prior))))
 :hints (("Goal" :use ((:instance s14-public-fitted-register-on-the-real-rising-edge (name (cadr row))))
   :in-theory (union-theories '(s14-public-previous-term s14-public-risen-term
                          m5d-vg-limited-projection m5d-vg-svar-projection)
                     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defun m5d-vg-field-widths (rows)
 (if (endp rows) t (and (member-equal (caddar rows) '(1 3 7 8 9)) (m5d-vg-field-widths (cdr rows)))))
(local (defthmd m5d-vg-raised-terms-agree
 (implies (and (bitp rst) (bitp rx) (m5d-vg-field-widths rows))
  (equal (s14-public-read-fields rows (s14-public-native-high prior rst rx))
         (svexlist-eval (m5d-vg-fitted-terms rows) (s14-public-native-base rst rx prior))))
 :hints (("Goal" :induct (m5d-vg-field-widths rows)
  :in-theory (union-theories '(m5d-vg-field-widths s14-public-read-fields m5d-vg-fitted-terms
     m5d-vg-next-field-is-native-half-clock svexlist-eval car-cons cdr-cons (:e svexlist-eval))
      (theory 'minimal-theory))))))
(local (defthmd m5d-vg-nth-of-expressions
 (implies (and (natp i) (< i (len terms)))
    (equal (svex-eval (nth i terms) env) (nth i (svexlist-eval terms env))))
 :hints (("Goal" :induct (nth i terms) :in-theory (enable svexlist-eval nth)))))
(local (defthmd m5d-vg-decoded-environment
 (equal (svex-alist-eval (m5d-vg-decoder-bindings) env)
        (list (cons "pc" (nth 2 (m5d-vg-cursor-view env))) (cons "pos" (nth 8 (m5d-vg-cursor-view env)))))
 :hints (("Goal"
  :use ((:instance m5d-vg-old-terms-agree (rows *m5d-vg-cursor-fields*)))
  :in-theory (union-theories '(m5d-vg-decoder-bindings m5d-vg-cursor-view svex-alist-eval m5d-vg-nth-of-expressions
                   m5d-vg-old-terms-agree (:e len) (:e m5d-vg-prior-terms) (:e natp) (:e <)
                   car-cons cdr-cons (:e svar-p) (:e svex-alist-eval) (:e svar-fix)) (theory 'minimal-theory))
  :do-not-induct t))))
(local (defthmd m5d-vg-decoded-physical-prior
 (equal (svexlist-eval (m5d-vg-decoder) env)
        (s14-progress-decode (nth 2 (m5d-vg-cursor-view env)) (nth 8 (m5d-vg-cursor-view env))))
 :hints (("Goal" :in-theory (union-theories '(m5d-vg-decoder svexlist-eval-of-svexlist-subst
                                  m5d-vg-decoded-environment s14-progress-decode) (theory 'minimal-theory))))))
(local (defthmd m5d-vg-eval-pairlis
 (implies (and (svarlist-p keys) (<= (len keys) (len vals)))
   (equal (svex-alist-eval (pairlis$ keys vals) env) (pairlis$ keys (svexlist-eval vals env))))
 :hints (("Goal" :induct (pairlis$ keys vals) :in-theory (enable pairlis$ svex-alist-eval svexlist-eval svarlist-p)))))
(local (defthmd m5d-vg-eval-take
 (implies (and (natp n) (<= n (len vals)))
   (equal (svexlist-eval (take n vals) env) (take n (svexlist-eval vals env))))
 :hints (("Goal" :induct (take n vals) :in-theory (enable svexlist-eval take)))))
(local (defthmd m5d-vg-append-pairlis
 (implies (equal (len a) (len x))
   (equal (pairlis$ (append a b) (append x y)) (append (pairlis$ a x) (pairlis$ b y))))
 :hints (("Goal" :induct (pairlis$ a x) :in-theory (enable pairlis$)))))
(defun m5d-vg-environment-groups (words decoder)
 (append (pairlis$ (strip-cars *m5d-vg-cursor-fields*) words)
   '(("rst_n" . 1) ("cancel" . 0) ("start" . 0) ("first_pos" . 0) ("last_pos" . 0))
   (pairlis$ '("op" "block_first" "block_last" "ni" "nj" "nk") (take 6 decoder))
   '(("div_ready" . 1) ("div_valid" . 1) ("div_fault" . 0) ("root_ready" . 1) ("root_valid" . 1)
     ("root_fault" . 0) ("exp_valid" . 1) ("exp_fault" . 0) ("exp_range" . 0))))
(local (defthmd m5d-vg-reference-env-layout
 (implies (equal (len words) 10)
   (equal (pairlis$ *s14-cursor-inputs* (append words '(1 0 0 0 0) (take 6 decoder) '(1 1 0 1 1 0 1 0 0)))
          (m5d-vg-environment-groups words decoder)))
 :hints (("Goal" :use (
  (:instance m5d-vg-append-pairlis (a '("busy" "fault" "pc" "age" "ii" "jj" "kk" "ell" "pos" "last_q"))
       (b '("rst_n" "cancel" "start" "first_pos" "last_pos" "op" "block_first" "block_last" "ni" "nj" "nk"
               "div_ready" "div_valid" "div_fault" "root_ready" "root_valid" "root_fault" "exp_valid" "exp_fault" "exp_range"))
       (x words) (y (append '(1 0 0 0 0) (take 6 decoder) '(1 1 0 1 1 0 1 0 0))))
  (:instance m5d-vg-append-pairlis (a '("rst_n" "cancel" "start" "first_pos" "last_pos"))
       (b '("op" "block_first" "block_last" "ni" "nj" "nk" "div_ready" "div_valid" "div_fault"
             "root_ready" "root_valid" "root_fault" "exp_valid" "exp_fault" "exp_range"))
       (x '(1 0 0 0 0)) (y (append (take 6 decoder) '(1 1 0 1 1 0 1 0 0))))
  (:instance m5d-vg-append-pairlis (a '("op" "block_first" "block_last" "ni" "nj" "nk"))
       (b '("div_ready" "div_valid" "div_fault" "root_ready" "root_valid" "root_fault" "exp_valid" "exp_fault" "exp_range"))
       (x (take 6 decoder)) (y '(1 1 0 1 1 0 1 0 0))))
 :in-theory (union-theories '(m5d-vg-environment-groups (:e binary-append) (:e pairlis$) (:e len)
       (:e strip-cars) acl2::len-of-take (:e nfix)) (theory 'minimal-theory)) :do-not-induct t))))
(local (defthmd m5d-vg-source-bindings-eval
 (equal (svex-alist-eval (m5d-vg-source-bindings) env)
        (m5d-vg-environment-groups (m5d-vg-cursor-view env)
          (s14-progress-decode (nth 2 (m5d-vg-cursor-view env)) (nth 8 (m5d-vg-cursor-view env)))))
 :hints (("Goal" :use ((:instance m5d-vg-old-terms-agree (rows *m5d-vg-cursor-fields*))
                        (:instance m5d-vg-eval-take (n 6) (vals (m5d-vg-decoder)))
                        m5d-vg-decoded-physical-prior)
 :in-theory (union-theories '(m5d-vg-source-bindings m5d-vg-environment-groups m5d-vg-cursor-view
      svex-alist-eval-of-append m5d-vg-eval-pairlis m5d-vg-eval-take
      (:e m5d-vg-prior-terms) (:e m5d-vg-decoder) (:e take) (:e len) (:e <) (:e natp)
      (:e strip-cars) (:e svarlist-p) svex-alist-eval svex-eval-of-quoted (:e svex-kind)
      (:e svex-quote->val) car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e svar-p) (:e svar-fix))
      (theory 'minimal-theory))
 :do-not-induct t))))
(local (defthmd m5d-vg-view-length
 (equal (len (m5d-vg-cursor-view env)) 10)
 :hints (("Goal" :in-theory (union-theories '(m5d-vg-cursor-view s14-public-read-fields len
             (:e car) (:e cdr) (:e consp) car-cons cdr-cons (:e len) (:e binary-+)) (theory 'minimal-theory))))))
(defthmd m5d-vg-expected-words-are-the-fitted-cursor-scheduler
 (equal (svexlist-eval (m5d-vg-source-terms) env)
        (cadr (s14-progress-row (m5d-vg-cursor-view env) *m5d-vg-healthy-status*)))
 :hints (("Goal" :in-theory (union-theories '(m5d-vg-source-terms svexlist-rewrite-top-correct
    svexlist-eval-of-svexlist-subst m5d-vg-source-bindings-eval s14-progress-row
    m5d-vg-reference-env-layout m5d-vg-view-length (:e logbit) cdr-cons car-cons (:e cdr) (:e car))
    (theory 'minimal-theory)) :do-not-induct t)))
(local (defthmd m5d-vg-take-ten
 (equal (take 10 x) (list (nth 0 x) (nth 1 x) (nth 2 x) (nth 3 x) (nth 4 x) (nth 5 x) (nth 6 x) (nth 7 x) (nth 8 x) (nth 9 x)))
 :hints (("Goal" :expand ((:free (x) (take 0 x)) (:free (x) (take 1 x)) (:free (x) (take 2 x)) (:free (x) (take 3 x)) (:free (x) (take 4 x)) (:free (x) (take 5 x)) (:free (x) (take 6 x)) (:free (x) (take 7 x)) (:free (x) (take 8 x)) (:free (x) (take 9 x)) (:free (x) (take 10 x))
                         (:free (x) (nth 0 x)) (:free (x) (nth 1 x)) (:free (x) (nth 2 x)) (:free (x) (nth 3 x)) (:free (x) (nth 4 x)) (:free (x) (nth 5 x)) (:free (x) (nth 6 x)) (:free (x) (nth 7 x)) (:free (x) (nth 8 x)) (:free (x) (nth 9 x)))
    :in-theory (enable take nth)
    :do-not-induct t))))
(local (defthm m5d-vg-ten-terms-are-all-words
 (implies (equal (len terms) 10)
   (equal (svexlist-eval terms env) (list (svex-eval (nth 0 terms) env)
    (svex-eval (nth 1 terms) env)
    (svex-eval (nth 2 terms) env)
    (svex-eval (nth 3 terms) env)
    (svex-eval (nth 4 terms) env)
    (svex-eval (nth 5 terms) env)
    (svex-eval (nth 6 terms) env)
    (svex-eval (nth 7 terms) env)
    (svex-eval (nth 8 terms) env)
    (svex-eval (nth 9 terms) env))))
 :hints (("Goal" :use ((:instance m5d-vg-take-ten (x (svexlist-eval terms env))))
  :in-theory (e/d (m5d-vg-nth-of-expressions acl2::take-of-len-free)
                   (svexlist-eval nth svex-eval take)) :do-not-induct t)) :rule-classes nil))
(defun m5d-vg-known-words (env)
 (and (svex-env-boolmasks-ok env (m5d-vg-mask 0))
      (svex-env-boolmasks-ok env (m5d-vg-mask 1))
      (svex-env-boolmasks-ok env (m5d-vg-mask 2))
      (svex-env-boolmasks-ok env (m5d-vg-mask 3))
      (svex-env-boolmasks-ok env (m5d-vg-mask 4))
      (svex-env-boolmasks-ok env (m5d-vg-mask 5))
      (svex-env-boolmasks-ok env (m5d-vg-mask 6))
      (svex-env-boolmasks-ok env (m5d-vg-mask 7))
      (svex-env-boolmasks-ok env (m5d-vg-mask 8))
      (svex-env-boolmasks-ok env (m5d-vg-mask 9))))
(defthmd m5d-vg-all-ten-certified-native-words-match
 (implies (and (m5d-vg-known-words env) (equal (svex-eval (m5d-vg-running) env) 1))
  (equal (svexlist-eval (m5d-vg-fitted-terms *m5d-vg-cursor-fields*) env)
         (svexlist-eval (m5d-vg-source-terms) env)))
 :hints (("Goal" :use ((:instance m5d-vg-ten-terms-are-all-words (terms (m5d-vg-fitted-terms *m5d-vg-cursor-fields*)))
                       (:instance m5d-vg-ten-terms-are-all-words (terms (m5d-vg-source-terms)))
                       m5d-vg-busy-next-clock m5d-vg-fault-next-clock m5d-vg-pc-next-clock m5d-vg-age-next-clock m5d-vg-i-next-clock m5d-vg-j-next-clock m5d-vg-k-next-clock m5d-vg-layer-next-clock m5d-vg-position-next-clock m5d-vg-limit-next-clock)
  :in-theory (union-theories '(m5d-vg-known-words (:e len) (:e m5d-vg-fitted-terms)
                   (:e m5d-vg-source-terms)) (theory 'minimal-theory)) :do-not-induct t)))
(defthmd m5d-native-half-clock-advances-the-entire-fitted-cursor
 (let ((base (s14-public-native-base rst rx prior)))
  (implies (and (bitp rst) (bitp rx) (m5d-vg-known-words base)
                (equal (svex-eval (m5d-vg-running) base) 1))
    (equal (m5d-vg-cursor-view (s14-public-native-high prior rst rx))
           (cadr (s14-progress-row (m5d-vg-cursor-view base) *m5d-vg-healthy-status*)))))
 :hints (("Goal" :use ((:instance m5d-vg-raised-terms-agree (rows *m5d-vg-cursor-fields*))
                    (:instance m5d-vg-all-ten-certified-native-words-match (env (s14-public-native-base rst rx prior)))
                    (:instance m5d-vg-expected-words-are-the-fitted-cursor-scheduler (env (s14-public-native-base rst rx prior))))
          :in-theory (union-theories '(m5d-vg-cursor-view (:e m5d-vg-field-widths))
                                    (theory 'minimal-theory)) :do-not-induct t)))
(local (defthmd m5d-vg-healthy-status-bits
 (let ((o (car (m5d-expected-active-row s dec *m5d-vg-healthy-status*))))
   (and (equal (nth 5 o) 0) (equal (nth 6 o) 0)))
 :hints (("Goal" :in-theory (union-theories '(m5d-expected-active-row s14-control-expected
             s14-b nth (:e logbit) (:e s14-b) (:e eql) (:e equal) (:e not)
             (:e car) (:e cdr) car-cons cdr-cons (:e zp) (:e binary-+))
             (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd m5d-vg-good-reference-does-not-fault
 (let* ((s (list 1 0 pc age i j k ell pos limit)) (obs (car (s14-progress-row s *m5d-vg-healthy-status*))))
  (implies (s14-progress-domain s) (and (equal (nth 5 obs) 0) (equal (nth 6 obs) 0))))
 :hints (("Goal" :use ((:instance m5d-live-controller-uses-the-specified-port-words (status *m5d-vg-healthy-status*)))
  :in-theory (union-theories '(s14-progress-domain m5d-vg-healthy-status-bits
              (:e unsigned-byte-p) car-cons cdr-cons (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))
(defthmd m5d-native-half-clock-advances-m1-and-decrements-the-deadline
 (b* ((base (s14-public-native-base rst rx prior))
      (s (list 1 0 pc age i j k ell pos limit)) (next (m5d-vg-cursor-view (s14-public-native-high prior rst rx)))
      (before (acl2::m5d-logical-cursor s)) (after (acl2::m5d-logical-cursor next)))
   (implies (and (bitp rst) (bitp rx) (m5d-vg-known-words base) (equal (svex-eval (m5d-vg-running) base) 1)
                 (equal (m5d-vg-cursor-view base) s) (s14-progress-domain s))
      (and (equal next (acl2::m5d-pc-target pc age i j k ell pos limit))
           (equal after (acl2::m5d-next-program-cursor before))
           (equal (acl2::m5d-clock-budget after) (1- (acl2::m5d-clock-budget before))))))
 :hints (("Goal" :use (m5d-native-half-clock-advances-the-entire-fitted-cursor
               m5d-vg-good-reference-does-not-fault
               (:instance m5d-actual-fitted-clock-refines-the-m1-cursor-and-deadline (status *m5d-vg-healthy-status*)))
  :in-theory (union-theories '((:e unsigned-byte-p)) (theory 'minimal-theory)) :do-not-induct t)))

