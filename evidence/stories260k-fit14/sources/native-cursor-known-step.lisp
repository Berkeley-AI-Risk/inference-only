(in-package "SV")
(include-book "native-cursor-observed" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (acl2::set-slow-alist-action nil))

(defund s14-native-cursor-control-words-known (registers)
  (svex-env-check-boolmasks (s14-public-width-masks *m5d-vg-cursor-fields*)
                           registers))

(local
 (defthmd s14-known-truncation-supplies-the-cursor-mask
   (implies (and (natp width) (integerp (4vec-concat width value 0)))
     (4vec-boolmaskp value (logmask width)))
   :hints (("Goal"
      :in-theory (e/d (4vec-concat 4vec-boolmaskp 4vec 4vec->lower 4vec->upper
                       bitops::logand-with-bitmask bitops::bitmaskp-of-logmask
                       bitops::integer-length-of-logmask bitops::loghead-of-logxor
                       bitops::logxor-of-self)
                      (logmask))))))

(local
 (defthmd s14-eval-a-physical-cursor-word
   (implies (member-equal (caddr row) '(1 3 7 8 9))
     (equal (svex-eval (s14-public-previous-term row) env)
            (4vec-concat (caddr row)
                         (svex-env-lookup (s14-public-register-key (cadr row)) env)
                         0)))
   :hints (("Goal"
      :in-theory (enable s14-public-previous-term s14-public-limit-term
                         svex-eval svexlist-eval svex-apply)
      :do-not-induct t))))

(local
 (defthmd s14-numeric-fitted-fields-supply-their-own-known-bit-masks
   (implies (and (m5d-vg-field-widths rows)
                 (acl2::integer-listp (s14-public-read-fields rows registers)))
     (svex-env-check-boolmasks (s14-public-width-masks rows) registers))
   :hints (("Goal"
      :induct (s14-public-read-fields rows registers)
      :in-theory (e/d (m5d-vg-field-widths acl2::integer-listp
                       s14-public-read-fields s14-public-width-masks
                       svex-env-check-boolmasks
                       s14-eval-a-physical-cursor-word
                       s14-known-truncation-supplies-the-cursor-mask
                       logmask)
                      (s14-public-previous-term s14-public-limit-term
                       svex-eval svex-apply 4vec-concat)))
     ("Subgoal *1/2"
      :use ((:instance s14-known-truncation-supplies-the-cursor-mask
              (width (caddr (car rows)))
              (value (svex-env-lookup (s14-public-register-key (cadr (car rows))) registers))))))))

(local
 (defun s14-numeric-program-layout-p (rows)
   (if (endp rows) t
     (and (integerp (nth 1 (car rows)))
          (s14-numeric-program-layout-p (cdr rows))))))

(local
 (defthm s14-first-pc-of-a-numeric-row
   (implies (and (natp n) (< n (len rows)) (s14-numeric-program-layout-p rows))
     (integerp (nth 1 (nth n rows))))
   :hints (("Goal" :induct (nth n rows)))))

(local
 (defthmd s14-first-pc-is-numeric-in-the-program-layout
   (implies (and (natp pc) (< pc 104))
     (integerp (acl2::m5d-first-pc pc)))
   :hints (("Goal"
      :use ((:instance s14-first-pc-of-a-numeric-row (n pc) (rows acl2::*m5d-program-layout*)))
      :in-theory (union-theories '(acl2::m5d-first-pc acl2::m5d-layout (:e len)
                                   (:e s14-numeric-program-layout-p))
                                 (theory 'minimal-theory))
      :do-not-induct t))))

(local
 (defthmd s14-cursor-target-has-numeric-control-words
   (implies (and (integerp age) (integerp i) (integerp j) (integerp k)
                 (integerp ell) (integerp pos) (integerp limit)
                 (natp pc) (< pc 104))
     (acl2::integer-listp (acl2::m5d-pc-target pc age i j k ell pos limit)))
   :hints (("Goal"
      :use s14-first-pc-is-numeric-in-the-program-layout
      :in-theory (e/d (acl2::m5d-pc-target acl2::m5d-next-block-site acl2::integer-listp)
                      (acl2::m5d-pc-class acl2::m5d-first-pc))
      :do-not-induct t))))

(local
 (defthmd s14-progress-domain-types-the-cursor-numbers
   (implies (s14-progress-domain (list 1 0 pc age i j k ell pos limit))
     (and (natp pc) (< pc 104) (integerp age) (integerp i) (integerp j)
          (integerp k) (integerp ell) (integerp pos) (integerp limit)))
   :hints (("Goal"
      :in-theory (union-theories '(s14-progress-domain unsigned-byte-p integer-range-p natp
               (:definition nth) (:e zp) (:e binary-+) (:e car) (:e cdr)
               car-cons cdr-cons)
                 (theory 'minimal-theory))
      :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-fitted-running-cursor-has-known-successor-words
  (let ((s (list 1 0 pc age i j k ell pos limit))
        (next (s14-public-native-high prior 1 rx)))
    (implies (and (bitp rx) (equal (m5d-vg-cursor-view prior) s)
                  (s14-progress-domain s)
                  (m5d-vg-known-words (s14-public-native-base 1 rx prior))
                  (m5d-vg-uncancelled prior rx)
                  (m5d-vg-healthy-contacts prior rx))
      (and (acl2::integer-listp (m5d-vg-cursor-view next))
           (s14-native-cursor-control-words-known next))))
  :hints (("Goal"
     :use (m5d-routed-cursor-advances-m1-from-the-actual-prior-registers
           s14-cursor-target-has-numeric-control-words
           s14-progress-domain-types-the-cursor-numbers
           (:instance s14-numeric-fitted-fields-supply-their-own-known-bit-masks
             (rows *m5d-vg-cursor-fields*)
             (registers (s14-public-native-high prior 1 rx))))
     :in-theory (union-theories '(s14-native-cursor-control-words-known
                  m5d-vg-cursor-view (:e m5d-vg-field-widths))
                (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t)))
