(in-package "SV")
(include-book "native-effect-fetch-total" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-effect-m1-fetch" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(defthmd s14-fetch-actual-board-selects-the-unique-bank-case-for-both-original-operand-fetch-phases
 (b* ((view (m5d-vg-cursor-view prior)) (env (s14-public-native-base 1 rx prior))
      (site (s14-fetch-determined-site pc age prior rx))
      (pre (s14-public-native-pre prior 1 rx)) (post (s14-public-native-post prior 1 rx))
      (roles (s14-fetch-table-roles site)) (rows (s14-effect-sample-port-locations
                 (s14-fetch-table-ports site (s14-fetch-site-layer view)) nil pre post))
      (ordered (s14-order-physical-reads roles rows))
      ((mv rec gh) (s14-physical-record pre post edge ghost)) ((mv & effects commit) (acl2::tp-cycle (list 1 rx) edge rom s)))
  (implies (and (bitp rx) (s14-native-legal-control-statep prior) (s14-native-non-exp-cursor-status-state-known prior)
       (s14-effect-old-service-fields-agree prior s) (acl2::tp-get :plan s) (not (acl2::tp-get :tx s))
       (not (s14-effect-m1-clear-p (s14-m1-received-frame s)))
       (natp pc) (< pc 104) (or (equal age 0) (equal age 1))
       (s14-fetch-source-cursor-p pc age view) (s14-fetch-selected-field-known-p pc age env)
       (equal age (nfix (acl2::tp-get :age s))) (equal (car ghost) (acl2::tp-get :owner s))
       (s14-fetch-each-argument-routed-p roles rows (s14-fetch-m1-phase-arguments s rom)))
   (and (acl2::tp-v2-effects-okp effects (cadr rec)) (equal commit nil)
        (equal (cadr rec) (s14-lane-events :read (car ghost) ordered))
        (equal gh (list (car ghost) (append (if (equal age 0) nil (cadr ghost)) (s14-address-history ordered)))))))
 :hints (("Goal" :use (s14-fetch-a-legal-original-pc-and-aged-clock-determine-an-actual-covered-site
     (:instance s14-fetch-both-original-m1-phases-accept-the-actual-clock-from-the-individual-positive-operand-relations
                 (site (s14-fetch-determined-site pc age prior rx))))
     :in-theory (union-theories '(s14-fetch-determined-site nth (:e zp) (:e binary-+) car-cons cdr-cons)
         (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defun s14-fetch-exact-indexed-triples (sites)
 (if (endp sites) t
  (let ((site (car sites)))
   (and (natp (nth 2 site)) (equal site (list (nth 0 site) (nth 1 site) (nth 2 site)))
        (s14-fetch-exact-indexed-triples (cdr sites))))))
(assert-event (s14-fetch-exact-indexed-triples *s14-effect-fetch-sites*))
(local (defthmd s14-fetch-exact-triple-member
 (implies (and (s14-fetch-exact-indexed-triples sites) (member-equal site sites))
    (and (natp (nth 2 site)) (equal (list (nth 0 site) (nth 1 site) (nth 2 site)) site)))
 :hints (("Goal" :induct (len sites) :in-theory (union-theories '((:induction len) s14-fetch-exact-indexed-triples
                 member-equal endp) (theory 'minimal-theory))))))
(defthmd s14-fetch-no-second-bank-case-can-describe-the-same-physical-pc-and-age
 (implies (and (s14-fetch-pinned-site-p site prior rx) (equal (nth 0 site) pc) (equal (nth 1 site) age))
   (equal (s14-fetch-determined-site pc age prior rx) site))
 :hints (("Goal" :use ((:instance s14-fetch-exact-triple-member (sites *s14-effect-fetch-sites*)))
   :in-theory (union-theories '(s14-fetch-pinned-site-p s14-fetch-determined-site (:e s14-fetch-exact-indexed-triples) nfix natp)
          (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
