(in-package "SV")
(include-book "native-short-issue-contacts" :uncertified-okp nil :skip-proofs-okp nil
  :defaxioms-okp nil :ttags :all)

(defun s14-short-issue-sites-in-range (lo hi sites)
  (if (endp sites) nil
    (let ((pc (car sites)))
      (if (and (<= lo pc) (< pc hi))
          (cons pc (s14-short-issue-sites-in-range lo hi (cdr sites)))
        (s14-short-issue-sites-in-range lo hi (cdr sites))))))

(defthmd s14-short-issue-range-uses-listed-sites
  (implies (member-equal pc (s14-short-issue-sites-in-range lo hi sites))
           (member-equal pc sites))
  :hints (("Goal" :induct (s14-short-issue-sites-in-range lo hi sites)
    :in-theory (union-theories '(s14-short-issue-sites-in-range member-equal
      endp car-cons cdr-cons) (theory 'minimal-theory)))))

(defun s14-short-issue-clock-proofs (sites)
  (declare (xargs :mode :program))
  (if (endp sites) nil
    (let ((pc (car sites)))
      (prog2$ (cw "Checking fit14 V2 ISSUE words at PC ~x0~%" pc)
        (acons pc (s14-public-proof-for-difference (s14-short-issue-clock-miter pc) nil)
               (s14-short-issue-clock-proofs (cdr sites)))))))

(defun s14-short-issue-clock-proofs-valid (proofs)
  (if (endp proofs) t
    (and (consp (car proofs))
         (s14-snapshot-verified-proof (s14-short-issue-clock-miter (caar proofs)) nil (cdar proofs))
         (s14-short-issue-clock-proofs-valid (cdr proofs)))))

(defthmd s14-short-issue-clock-proof-for-listed-site
   (implies (and (member-equal pc (strip-cars proofs))
                 (s14-short-issue-clock-proofs-valid proofs))
     (s14-snapshot-verified-proof (s14-short-issue-clock-miter pc) nil
                                  (cdr (assoc-equal pc proofs))))
   :hints (("Goal" :induct (len proofs)
     :in-theory (union-theories '((:induction len) s14-short-issue-clock-proofs-valid
       strip-cars assoc-equal member-equal endp car-cons cdr-cons) (theory 'minimal-theory)))))

; Bounded batches keep proof generation and LRAT checking in one reserved
; ACL2 lane. Each exported theorem carries only the selected site interval.
(defmacro s14-short-issue-certify-clock-range (lo hi theorem)
  `(encapsulate ()
     (local (value-triple (acl2::tshell-ensure)))
     (local (acl2::set-slow-alist-action nil))
     (local (acl2::memoize 's14-short-issue-bit-term :ideal-okp t))
     (local (acl2::memoize 's14-short-issue-word-term :ideal-okp t))
     (local (acl2::memoize 's14-short-issue-clock-miter :ideal-okp t))
     (local (defconst *s14-short-issue-clock-range*
              (s14-short-issue-sites-in-range ,lo ,hi *s14-short-issue-sites*)))
     (local (make-event
             (value (list 'defconst '*s14-short-issue-clock-proofs*
                       (list 'quote (s14-short-issue-clock-proofs *s14-short-issue-clock-range*))))))
     (local
      (defthmd s14-short-issue-clock-proofs-pass
        (and (equal (strip-cars *s14-short-issue-clock-proofs*) *s14-short-issue-clock-range*)
             (s14-short-issue-clock-proofs-valid *s14-short-issue-clock-proofs*))
        :hints (("Goal" :in-theory
          (union-theories '((:e strip-cars) (:e equal) (:e s14-short-issue-clock-proofs-valid))
                          (theory 'minimal-theory))))))
     (defthmd ,theorem
       (let* ((env (s14-public-native-base 1 rx prior))
              (rows (s14-short-issue-contact-rows pc)))
         (implies (and (bitp rx)
                       (member-equal pc (s14-short-issue-sites-in-range ,lo ,hi *s14-short-issue-sites*))
                       (equal (svex-eval (s14-short-issue-live-guard pc) env) 1))
           (s14-short-issue-observed-rows-p (strip-cars rows) rows (s14-short-issue-routed-words pc env)
             (s14-public-native-pre prior 1 rx) (s14-public-native-post prior 1 rx))))
       :hints (("Goal"
         :use (s14-short-issue-clock-proofs-pass
               (:instance s14-short-issue-range-uses-listed-sites
                  (lo ,lo) (hi ,hi) (sites *s14-short-issue-sites*))
               (:instance s14-short-issue-clock-proof-for-listed-site (proofs *s14-short-issue-clock-proofs*))
               (:instance s14-short-issue-the-verified-clock-matches-all-checked-observer-rows
                  (proof (cdr (assoc-equal pc *s14-short-issue-clock-proofs*)))))
         :in-theory (union-theories '((:e s14-short-issue-sites-in-range)) (theory 'minimal-theory))
         :do-not '(preprocess) :do-not-induct t)))))

