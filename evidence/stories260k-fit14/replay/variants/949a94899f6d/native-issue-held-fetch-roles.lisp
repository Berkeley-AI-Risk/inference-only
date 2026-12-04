(in-package "SV")

(include-book "native-short-issue-history" :dir :fit14-short :uncertified-okp nil
              :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s14-issue-held-fetch-roles-match-p (pc prior rx ghost)
  (s14-short-issue-held-sources-p
    (cadr (nth pc *s14-native-observer-roles*))
    (cadr ghost) (s14-public-native-pre prior 1 rx)
    (s14-fast-age-two-payload (s14-public-native-base 1 rx prior))))
