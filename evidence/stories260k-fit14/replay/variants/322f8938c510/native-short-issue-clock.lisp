(in-package "SV")
(include-book "native-short-issue-clock-0" :uncertified-okp nil :skip-proofs-okp nil
  :defaxioms-okp nil :ttags :all)
(include-book "native-short-issue-clock-35" :uncertified-okp nil :skip-proofs-okp nil
  :defaxioms-okp nil :ttags :all)
(include-book "native-short-issue-clock-70" :uncertified-okp nil :skip-proofs-okp nil
  :defaxioms-okp nil :ttags :all)

(local
 (defthmd s14-short-issue-partitions-cover-all-sites
   (implies (member-equal pc *s14-short-issue-sites*)
     (or (member-equal pc (s14-short-issue-sites-in-range 0 35 *s14-short-issue-sites*))
         (member-equal pc (s14-short-issue-sites-in-range 35 70 *s14-short-issue-sites*))
         (member-equal pc (s14-short-issue-sites-in-range 70 104 *s14-short-issue-sites*))))
   :hints (("Goal" :in-theory
     (union-theories '(member-equal (:e s14-short-issue-sites-in-range) (:e endp)
                     (:e equal) car-cons cdr-cons) (theory 'minimal-theory))
     :do-not-induct t))))

(defthmd s14-short-issue-the-real-clock-matches-all-checked-observer-rows
  (let* ((env (s14-public-native-base 1 rx prior))
         (rows (s14-short-issue-contact-rows pc)))
    (implies (and (bitp rx) (member-equal pc *s14-short-issue-sites*)
                  (equal (svex-eval (s14-short-issue-live-guard pc) env) 1))
      (s14-short-issue-observed-rows-p (strip-cars rows) rows (s14-short-issue-routed-words pc env)
        (s14-public-native-pre prior 1 rx) (s14-public-native-post prior 1 rx))))
  :hints (("Goal"
    :use (s14-short-issue-the-real-clock-rows-0-34
          s14-short-issue-the-real-clock-rows-35-69
          s14-short-issue-the-real-clock-rows-70-103
          s14-short-issue-partitions-cover-all-sites)
    :in-theory (theory 'minimal-theory)
    :do-not '(preprocess) :do-not-induct t)))
