; Join the two fitted attention FETCH clocks to the reached K/V cell.
(in-package "SV")

(include-book "native-fetch-reached-v2" :dir :fit14-fetch-data
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-short-issue-kv" :dir :fit14-short
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-issue-held-fetch-roles"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local
 (defthmd s14-special-kv-intake-prefix-fixes-the-entry-pc-and-age
   (implies (s14-intake-prefix-p prior rx0 rx1 rx2 pc i j k ell pos limit)
     (and (equal (nth 2 (m5d-vg-cursor-view prior)) pc)
          (equal (nth 3 (m5d-vg-cursor-view prior)) 0)))
   :hints (("Goal"
     :in-theory (union-theories '(s14-intake-prefix-p nth (:e zp) (:e binary-+)
                   car-cons cdr-cons)
        (theory 'minimal-theory))))))

(defthmd s14-reached-kv-fetch-clock-qualifies-the-original-capture-and-hold
  (b* ((rom (acl2::stories260k-fixed-rom))
       (old (s14-fetch-storage-prefix :x history powerup))
       (prior (car old)) (ref (caddr old)))
    (implies (and (s14-scratch-service-history-inputs history 1 rom
                    (s14-public-native-high (s14-native-cold powerup) 0 1)
                    (acl2::tp-reset))
                  (equal (acl2::m5ds-phase (list 1 rx0) ref) :run)
                  (s14-intake-kv-clock-p v prior rx0 rx1 rx2))
      (and (s14-intake-kv-prefix-p v prior rx0 rx1 rx2 history 1 rom)
           (s14-native-legal-control-statep prior))))
  :hints (("Goal"
    :use ((:instance s14-fetch-reached-scratch-cache-and-tape-agree-at-the-same-old-prefix
            (bank :x) (probe 0))
          (:instance s14-fetch-storage-prefix-has-the-original-service-endpoint (bank :x))
          (:instance s14-special-kv-intake-prefix-fixes-the-entry-pc-and-age
            (prior (car (s14-fetch-storage-prefix :x history powerup)))
            (pc (s14-intake-kv-pc v))
            (i (nth 4 (m5d-vg-cursor-view (car (s14-fetch-storage-prefix :x history powerup)))))
            (j (nth 5 (m5d-vg-cursor-view (car (s14-fetch-storage-prefix :x history powerup)))))
            (k (nth 6 (m5d-vg-cursor-view (car (s14-fetch-storage-prefix :x history powerup)))))
            (ell (nth 7 (m5d-vg-cursor-view (car (s14-fetch-storage-prefix :x history powerup)))))
            (pos (nth 8 (m5d-vg-cursor-view (car (s14-fetch-storage-prefix :x history powerup)))))
            (limit (nth 9 (m5d-vg-cursor-view (car (s14-fetch-storage-prefix :x history powerup))))))
          (:instance s14-joint-running-effect-cursor-and-transaction-are-the-original
            (rom (acl2::stories260k-fixed-rom)) (pins (list 1 rx0))
            (prior (car (s14-fetch-storage-prefix :x history powerup)))
            (phase (cadr (s14-fetch-storage-prefix :x history powerup)))
            (ref (caddr (s14-fetch-storage-prefix :x history powerup)))))
    :in-theory (union-theories '(s14-intake-kv-prefix-p s14-intake-kv-source-aligned-p
          s14-intake-kv-reference s14-joint-public-and-storage-alignment
          m5ds-cache-engine-invariant s14-intake-kv-clock-p
          (:e natp) (:e equal) (:e assoc-equal) (:e nth) (:e zp) (:e binary-+)
          car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-reached-kv-special-argument-satisfies-the-fetch-intake-contact
  (b* ((rom (acl2::stories260k-fixed-rom))
       (pc (s14-intake-kv-pc v)) (role (s14-intake-kv-role v))
       (reads0 (s14-intake-ordered-rows pc prior rx0))
       (argument (s14-intake-kv-original-argument history 1 rom))
       (issue (s14-intake-age-two-state prior rx0 rx1))
       (addresses (s14-intake-history-addresses pc prior rx0 rx1))
       (pre (s14-public-native-pre issue 1 rx2))
       (payload (s14-fast-age-two-payload (s14-public-native-base 1 rx2 issue))))
    (implies (and (s14-intake-kv-prefix-p v prior rx0 rx1 rx2 history 1 rom)
                  (s14-native-legal-control-statep prior)
                  (s14-kv-depth-bits-known prior))
      (and (s14-intake-kv-age-zero-row-p v prior rx0 history 1 rom)
           (s14-fetch-history-intake-contacts-p (list role) (list argument)
                                               reads0 prior rx0 rx1 rx2)
           (s14-short-issue-held-source-p role addresses pre payload))))
  :hints (("Goal"
    :cases ((equal v nil))
    :use ((:instance s14-intake-kv-the-real-age-zero-read-supplies-the-exact-original-cache-row
            (rom (acl2::stories260k-fixed-rom)) (start 1))
          (:instance s14-intake-kv-original-word-discharges-the-packed-source-handoff
            (rom (acl2::stories260k-fixed-rom)) (start 1))
          (:instance s14-short-issue-pc43-and-pc51-reuse-the-original-kv-fetch-and-hold-proof
            (rom (acl2::stories260k-fixed-rom)) (start 1)))
    :in-theory (union-theories '(s14-intake-kv-age-zero-row-p
          s14-fetch-history-intake-contacts-p s14-intake-kv-pc s14-intake-kv-role
          s14-role-name s14-intake-ordinarily-signed-role-p
          (:e member-equal) (:e equal) (:e endp) (:e consp) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-kv-contact-and-the-other-held-roles-supply-the-v2-issue-condition
  (b* ((rom (acl2::stories260k-fixed-rom))
       (pc (s14-intake-kv-pc v))
       (roles (cadr (nth pc *s14-native-observer-roles*)))
       (issue (s14-intake-age-two-state prior rx0 rx1))
       (pre (s14-public-native-pre issue 1 rx2))
       (payload (s14-fast-age-two-payload (s14-public-native-base 1 rx2 issue))))
    (implies (and (s14-intake-kv-prefix-p v prior rx0 rx1 rx2 history 1 rom)
                  (s14-native-legal-control-statep prior)
                  (s14-kv-depth-bits-known prior)
                  (equal (cadr ghost) (s14-intake-history-addresses pc prior rx0 rx1))
                  (s14-short-issue-held-sources-p (take 2 roles) (cadr ghost) pre payload))
      (s14-issue-held-fetch-roles-match-p pc issue rx2 ghost)))
  :hints (("Goal"
    :use ((:instance s14-short-issue-pc43-and-pc51-complete-the-observer-source-provider
            (rom (acl2::stories260k-fixed-rom)) (start 1)))
    :in-theory (union-theories '(s14-issue-held-fetch-roles-match-p)
       (theory 'minimal-theory)))))
