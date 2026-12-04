(in-package "SV")

(include-book "native-intake-kv-fetch" :uncertified-okp nil :skip-proofs-okp nil
  :defaxioms-okp nil :ttags :all)
(include-book "native-short-issue-history" :uncertified-okp nil :skip-proofs-okp nil
  :defaxioms-okp nil :ttags :all)
(local (include-book "std/lists/take" :dir :system))

(local
 (defthmd s14-short-issue-kv-third-argument-is-the-held-lane
   (let* ((pc (s14-intake-kv-pc v))
          (kind (s14-intake-kv-role v))
          (row (assoc-equal kind addresses))
          (lane (and row (nth (cadr row) acl2::*s14-native-event-lanes*))))
     (implies (and row lane)
       (equal (nth 2 (s14-observed-issue-args (cadr (nth pc *s14-native-observer-roles*))
                                            addresses (s14-control-sample :i pre) pre))
              (list (nth 2 row) (s14-lane-word lane nil pre)))))
   :hints (("Goal" :cases (v)
     :in-theory (union-theories '(s14-intake-kv-pc s14-intake-kv-role
       s14-observed-issue-args s14-role-name nth endp (:e nth) (:e zp) (:e endp)
       (:e eql) (:e consp) (:e equal) (:e binary-+) car-cons cdr-cons)
       (theory 'minimal-theory))
     :do-not-induct t))))

(defthmd s14-short-issue-pc43-and-pc51-reuse-the-original-kv-fetch-and-hold-proof
  (let* ((pc (s14-intake-kv-pc v))
         (kind (s14-intake-kv-role v))
         (issue (s14-intake-age-two-state prior rx0 rx1))
         (pre (s14-public-native-pre issue 1 rx2))
         (payload (s14-fast-age-two-payload (s14-public-native-base 1 rx2 issue)))
         (addresses (s14-intake-history-addresses pc prior rx0 rx1)))
    (implies (and (s14-intake-kv-prefix-p v prior rx0 rx1 rx2 history start rom)
                  (s14-native-legal-control-statep prior)
                  (s14-kv-depth-bits-known prior))
      (s14-short-issue-held-source-p kind addresses pre payload)))
  :hints (("Goal"
    :use (s14-intake-kv-v2-issue-reconstructs-the-original-cache-argument
          s14-intake-kv-the-real-age-zero-read-supplies-the-exact-original-cache-row
          s14-intake-kv-original-word-discharges-the-packed-source-handoff
          (:instance s14-short-issue-kv-third-argument-is-the-held-lane
            (addresses (s14-intake-history-addresses (s14-intake-kv-pc v) prior rx0 rx1))
            (pre (s14-public-native-pre (s14-intake-age-two-state prior rx0 rx1) 1 rx2))))
    :cases (v (equal (m5d-rkv-bank (nth 7 (m5d-vg-cursor-view prior))) 0))
    :in-theory (union-theories '(s14-intake-kv-age-zero-row-p s14-intake-special-source-p
      s14-intake-kv-lane-index s14-intake-kv-role s14-intake-kv-pc s14-intake-history-addresses
      s14-short-issue-keep-address-from-the-earliest-read s14-short-issue-held-source-p
      s14-role-name m5d-rkv-bank acl2::take-of-cons acl2::consp-of-take
      (:e nth) (:e take) (:e len) (:e nfix) (:e zp) (:e posp) (:e <)
      (:e member-equal) (:e equal) (:e consp) (:e binary-+) (:e not)
      car-cons cdr-cons)
      (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-short-issue-pc43-and-pc51-complete-the-observer-source-provider
  (let* ((pc (s14-intake-kv-pc v))
         (roles (cadr (nth pc *s14-native-observer-roles*)))
         (issue (s14-intake-age-two-state prior rx0 rx1))
         (pre (s14-public-native-pre issue 1 rx2))
         (payload (s14-fast-age-two-payload (s14-public-native-base 1 rx2 issue)))
         (addresses (s14-intake-history-addresses pc prior rx0 rx1)))
    (implies (and (s14-intake-kv-prefix-p v prior rx0 rx1 rx2 history start rom)
                  (s14-native-legal-control-statep prior)
                  (s14-kv-depth-bits-known prior)
                  (s14-short-issue-held-sources-p (take 2 roles) addresses pre payload))
      (s14-short-issue-held-sources-p roles addresses pre payload)))
  :hints (("Goal" :cases (v)
    :use (s14-short-issue-pc43-and-pc51-reuse-the-original-kv-fetch-and-hold-proof)
    :in-theory (union-theories '(s14-intake-kv-pc s14-intake-kv-role
      s14-short-issue-held-sources-p (:e take) (:e nth) (:e endp)
      car-cons cdr-cons) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
