; The same saved FETCH row supplies the ordered intake check and the held ISSUE role.
(in-package "SV")

(include-book "native-special-fetch-rows" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defun s14-special-fetch-role-p (bank)
  (member-eq bank '(:tape :weights :rotary :kc :vc :exp)))

(defthmd s14-special-source-at-the-captured-word-supplies-the-issue-payload
  (let ((env (s14-public-native-base 1 rx2 (s14-intake-age-two-state prior rx0 rx1))))
    (implies (s14-intake-special-source-p bank phase prior rx0 rx1 rx2 value)
      (and (equal (svex-eval (s14-fast-source-ready bank) env) 1)
           (equal (s14-fast-role-value bank (s14-fast-age-two-payload env)) value))))
  :hints (("Goal"
    :in-theory (union-theories '(s14-intake-special-source-p (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-special-literal-row-fields
   (and (equal (nth 2 row) (caddr row))
        (equal (nth 3 row) (cadddr row)))
   :hints (("Goal" :in-theory (enable nth) :do-not-induct t))))

(defthmd s14-special-source-and-retained-row-supply-the-two-operand-consumers
  (b* ((reads0-row (assoc-equal bank reads0))
       (row (or reads0-row (assoc-equal bank reads1)))
       (phase (if reads0-row 0 1))
       (lane (nth lane-index acl2::*s14-native-event-lanes*))
       (issue (s14-intake-age-two-state prior rx0 rx1))
       (pre (s14-public-native-pre issue 1 rx2))
       (env (s14-public-native-base 1 rx2 issue))
       (argument (list address value)))
    (implies (and (s14-special-fetch-role-p bank)
                  (equal row (list bank lane-index address value))
                  lane (equal (s14-lane-word lane nil pre) value)
                  (s14-intake-special-source-p bank phase prior rx0 rx1 rx2 value))
      (and (s14-intake-argument-p bank argument reads0 reads1 prior rx0 rx1 rx2)
           (s14-fetch-history-intake-contacts-p (list bank) (list argument) reads0 prior rx0 rx1 rx2)
           (s14-short-issue-held-source-p bank
             (append (s14-address-history reads0) (s14-address-history reads1))
             pre (s14-fast-age-two-payload env)))))
  :hints (("Goal"
    :use (s14-issue-special-held-contact-is-the-literal-retained-fetch-lane
          (:instance s14-special-source-at-the-captured-word-supplies-the-issue-payload
            (phase (if (assoc-equal bank reads0) 0 1))))
    :in-theory (union-theories '(s14-special-fetch-role-p s14-intake-argument-p
          s14-fetch-history-intake-contacts-p s14-role-name
          s14-intake-ordinarily-signed-role-p s14-special-literal-row-fields member-equal
          (:e member-equal) (:e equal) (:e symbolp) (:e endp)
          (:e nth) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
