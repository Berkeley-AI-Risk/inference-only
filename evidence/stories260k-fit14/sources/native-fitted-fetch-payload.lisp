(in-package "SV")

(make-event
 (let ((dir (if (acl2::include-book-dir :fit14-fetch-effects state)
                '(:dir :fit14-fetch-effects)
              nil)))
   (value `(include-book "native-effect-m1-selected-fetch" ,@dir
                         :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all))))

(defund s14-fitted-fetch-payloads-agree-with-original-instruction (prior rx rom ref)
  (b* ((view (m5d-vg-cursor-view prior))
       (pc (nth 2 view)) (age (nfix (acl2::tp-get :age ref)))
       (site (s14-fetch-determined-site pc age prior rx))
       (pre (s14-public-native-pre prior 1 rx))
       (post (s14-public-native-post prior 1 rx))
       (rows (s14-effect-sample-port-locations
               (s14-fetch-table-ports site (s14-fetch-site-layer view)) nil pre post)))
    (s14-fetch-each-argument-routed-p (s14-fetch-table-roles site) rows
                                     (s14-fetch-m1-phase-arguments ref rom))))
