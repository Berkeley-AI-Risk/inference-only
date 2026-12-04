(in-package "SV")
(include-book "native-effect-issue-controls" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-effect-phase-eval" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
; Slow units qualify requests against both registered busy and outstanding
; response valid. These are precisely the two old flags in the RTL ready equation.
(defund s14-phase-issue-cursor-p (pc view)
  (and (equal (nth 0 view) 1) (equal (nth 1 view) 0) (equal (nth 2 view) (nfix pc)) (equal (nth 3 view) 2)))
(defund s14-phase-slow-ready-p (pc prior rx)
 (let* ((kind (s14-ordinary-approved-engine pc)) (env (s14-public-native-base 1 rx prior)))
  (or (not (member-eq kind '(:divider :root)))
     (and (equal (svex-env-lookup (s14-ordinary-engine-wire kind) (s14-public-native-pre prior 1 rx)) 0)
          (equal (svex-eval (m5d-vg-status-bit (if (eq kind :root) "root_valid" "div_valid")) env) 0)))))
(assert-event (and (svex-lookup (s14-ordinary-engine-wire :divider) (cadr (s14-machine-tables)))
                   (svex-lookup (s14-ordinary-engine-wire :root) (cadr (s14-machine-tables)))))
(defthmd s14-phase-the-physical-issue-cut-is-active-on-the-sampled-cursor
 (let ((env (s14-public-native-base 1 rx prior)) (pre (s14-public-native-pre prior 1 rx)))
  (implies (and (equal (svex-env-lookup "chip/service/n216_7" pre) 1)
           (s14-phase-issue-cursor-p pc (m5d-vg-cursor-view prior)) (s14-phase-slow-ready-p pc prior rx))
     (equal (svex-eval (s14-ordinary-issue-guard pc) env) 1)))
 :hints (("Goal" :cases ((eq (s14-ordinary-approved-engine pc) :root) (eq (s14-ordinary-approved-engine pc) :divider))
    :use ((:instance m5d-vg-view-reads-the-actual-prior-registers (rst 1))
       (:instance s14-uart-base-and-command-cut-share-the-sampled-reset (rst 1))
       (:instance s14-public-native-preedge-snapshot-is-driven-by-the-fitted-equation (wire "chip/service/n216_7") (rst 1))
       (:instance s14-public-native-preedge-snapshot-is-driven-by-the-fitted-equation (wire (s14-ordinary-engine-wire :root)) (rst 1))
       (:instance s14-public-native-preedge-snapshot-is-driven-by-the-fitted-equation (wire (s14-ordinary-engine-wire :divider)) (rst 1)))
    :in-theory (union-theories '(s14-ordinary-issue-guard s14-phase-issue-cursor-p s14-phase-slow-ready-p
        s14-event-routed-reset-limit-is-the-public-bit s14-event-routed-old-field-of-environment s14-event-routed-eval-int
        s14-event-routed-vg-equal s14-event-routed-conjoin-selected-bit m5d-vg-all (:type-prescription nfix)
        member-equal endp (:e endp) (:e bitp) (:e s14-ordinary-engine-wire) (:e assoc-equal) (:e svex-lookup)
        (:e s14-machine-tables) (:e car) (:e cdr) (:e natp) (:e <) (:e integerp) car-cons cdr-cons)
        (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(local (defthmd s14-phase-check-of-list-means-each-individual-port-has-the-expected-value
 (implies (and (equal (svex-eval (s14-phase-check-each-consumer names selected) env) 1) (member-equal key names))
   (equal (svex-eval (s14-ordinary-engine-rise key) env) (if (eq key selected) 1 0)))
 :hints (("Goal" :induct (len names) :in-theory (union-theories '((:induction len) s14-phase-check-each-consumer
    s14-effect-fit-selects-on-real-four-valued-equality member-equal endp s14-event-routed-eval-int (:e integerp) car-cons cdr-cons)
            (theory 'minimal-theory))))))
(defthmd s14-phase-each-actual-fitted-engine-launches-if-and-only-if-this-original-instruction-selects-it
 (let ((env (s14-public-native-base 1 rx prior)) (pre (s14-public-native-pre prior 1 rx)))
 (implies (and (bitp rx) (s14-native-legal-control-statep prior) (s14-native-non-exp-cursor-status-state-known prior)
         (member-equal pc (reverse (s14-native-enable-site-range 104))) (member-equal key *s14-ordinary-all-engines*)
         (equal (svex-env-lookup "chip/service/n216_7" pre) 1)
         (s14-phase-issue-cursor-p pc (m5d-vg-cursor-view prior)) (s14-phase-slow-ready-p pc prior rx))
   (equal (svex-eval (s14-ordinary-engine-rise key) env) (if (eq key (s14-ordinary-approved-engine pc)) 1 0))))
 :hints (("Goal" :use (s14-phase-the-physical-issue-cut-is-active-on-the-sampled-cursor
        (:instance s14-phase-every-individual-consumer-receives-its-real-opcode-enable (env (s14-public-native-base 1 rx prior)))
        (:instance s14-non-exp-cursor-mask-follows-from-fitted-prior-state (rst 1))
        (:instance s14-phase-check-of-list-means-each-individual-port-has-the-expected-value
                   (names *s14-ordinary-all-engines*) (selected (s14-ordinary-approved-engine pc)) (env (s14-public-native-base 1 rx prior))))
   :in-theory (union-theories '(s14-phase-physical-issue-controls s14-effect-fit-selects-on-real-four-valued-equality
        s14-native-non-exp-cursor-mask-known s14-event-routed-eval-int (:e bitp) (:e integerp))
          (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
