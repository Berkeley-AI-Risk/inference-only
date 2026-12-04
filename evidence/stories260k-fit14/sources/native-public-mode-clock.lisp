(in-package "SV")
(include-book "native-public-mode-known" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-public-preedge" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-public-wire-view" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(defund s14-physical-owner-field (which regs)
 (svex-eval (s14-public-control-word (cdr (s14-public-mode-location which)) :old) regs))
(defund s14-fitted-public-mode (regs)
 (b* ((length (s14-physical-owner-field :length regs))
      (low-cache (s14-physical-owner-field :cached regs)))
 (list (s14-physical-owner-field :busy regs) (s14-physical-owner-field :sending regs)
       length (s14-public-cache-view length low-cache))))
(defund s14-fitted-owner-row (prior rst rx)
 (s14-public-packed-mode-row (s14-public-native-base rst rx prior)))
(defund s14-fitted-owner-inputs-known (prior rst rx)
 (svex-env-boolmasks-ok (s14-public-native-base rst rx prior) *s14-fitted-completion-inputs*))
(local (defthmd s14-general-mode-reset-pin-first
 (implies (bitp rst) (equal (svex-env-lookup "service_rst_n" (s14-public-base-env rst rx params prior)) rst))
 :hints (("Goal" :in-theory (enable s14-public-base-env svex-env-lookup bitp 4vec-fix 4vec-p)))))
(local (defthmd s14-fitted-mode-input-reset-pin
 (implies (bitp rst) (equal (svex-env-lookup "service_rst_n" (s14-public-native-base rst rx prior)) rst))
 :hints (("Goal" :use ((:instance s14-general-mode-reset-pin-first (params (cadddr (s14-machine-tables)))))
             :in-theory (union-theories '(s14-public-native-base) (theory 'minimal-theory))))))
(local (defthmd s14-actual-fitted-mode-cut-has-proper-widths
 (implies (and (bitp rst) (s14-fitted-owner-inputs-known prior rst rx))
       (s14-public-row-ready (s14-public-native-base rst rx prior)))
 :hints (("Goal" :use ((:instance s14-packed-owner-input-types-follow-from-physical-prior-registers
                            (env (s14-public-native-base rst rx prior))))
        :in-theory (union-theories '(s14-fitted-mode-input-reset-pin s14-fitted-owner-inputs-known)
                                   (theory 'minimal-theory))))))
(defthmd s14-real-clock-busy-matches-packed-ownership
 (implies (and (bitp rst) (bitp rx) (s14-fitted-owner-inputs-known prior rst rx))
   (equal (s14-physical-owner-field :busy (s14-public-native-high prior rst rx)) (nth 0 (s14-fitted-owner-row prior rst rx))))
 :hints (("Goal" :use ((:instance s14-actual-busy-is-a-public-owner-row-projection (env (s14-public-native-base rst rx prior))) (:instance s14-public-new-field-is-the-physical-output (field '("busy" "busy_Z" 1))))
   :in-theory (union-theories '(s14-actual-fitted-mode-cut-has-proper-widths s14-fitted-owner-row
      s14-fitted-owner-inputs-known s14-physical-owner-field s14-public-mode-pair s14-public-mode-location
       s14-public-real-front-control (:e member-equal) (:e member-eq)
      (:e s14-public-finite-width-p) (:e s14-machine-tables) (:e svex-lookup)
      (:e car) (:e cdr) car-cons cdr-cons) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
(defthmd s14-real-clock-sending-matches-packed-ownership
 (implies (and (bitp rst) (bitp rx) (s14-fitted-owner-inputs-known prior rst rx))
   (equal (s14-physical-owner-field :sending (s14-public-native-high prior rst rx)) (nth 1 (s14-fitted-owner-row prior rst rx))))
 :hints (("Goal" :use ((:instance s14-actual-sending-is-a-public-owner-row-projection (env (s14-public-native-base rst rx prior))) (:instance s14-public-new-field-is-the-physical-output (field '("sending" "sending" 1))))
   :in-theory (union-theories '(s14-actual-fitted-mode-cut-has-proper-widths s14-fitted-owner-row
      s14-fitted-owner-inputs-known s14-physical-owner-field s14-public-mode-pair s14-public-mode-location
       s14-public-real-front-control (:e member-equal) (:e member-eq)
      (:e s14-public-finite-width-p) (:e s14-machine-tables) (:e svex-lookup)
      (:e car) (:e cdr) car-cons cdr-cons) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
(defthmd s14-real-clock-length-matches-packed-ownership
 (implies (and (bitp rst) (bitp rx) (s14-fitted-owner-inputs-known prior rst rx))
   (equal (s14-physical-owner-field :length (s14-public-native-high prior rst rx)) (nth 2 (s14-fitted-owner-row prior rst rx))))
 :hints (("Goal" :use ((:instance s14-actual-length-is-a-public-owner-row-projection (env (s14-public-native-base rst rx prior))) (:instance s14-public-new-field-is-the-physical-output (field '("length" "length" 8))))
   :in-theory (union-theories '(s14-actual-fitted-mode-cut-has-proper-widths s14-fitted-owner-row
      s14-fitted-owner-inputs-known s14-physical-owner-field s14-public-mode-pair s14-public-mode-location
       s14-public-real-front-control (:e member-equal) (:e member-eq)
      (:e s14-public-finite-width-p) (:e s14-machine-tables) (:e svex-lookup)
      (:e car) (:e cdr) car-cons cdr-cons) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
(defthmd s14-real-clock-cached-matches-packed-ownership
 (implies (and (bitp rst) (bitp rx) (s14-fitted-owner-inputs-known prior rst rx))
   (equal (s14-physical-owner-field :cached (s14-public-native-high prior rst rx)) (4vec-concat 7 (nth 3 (s14-fitted-owner-row prior rst rx)) 0)))
 :hints (("Goal" :use ((:instance s14-actual-cached-is-a-public-owner-row-projection (env (s14-public-native-base rst rx prior))) (:instance s14-public-new-field-is-the-physical-output (field '("cached" "cached" 7))))
   :in-theory (union-theories '(s14-actual-fitted-mode-cut-has-proper-widths s14-fitted-owner-row
      s14-fitted-owner-inputs-known s14-physical-owner-field s14-public-mode-pair s14-public-mode-location
       s14-public-real-front-control (:e member-equal) (:e member-eq)
      (:e s14-public-finite-width-p) (:e s14-machine-tables) (:e svex-lookup)
      (:e car) (:e cdr) car-cons cdr-cons) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
(defthmd s14-real-clock-done-matches-packed-ownership
 (implies (and (bitp rst) (bitp rx) (s14-fitted-owner-inputs-known prior rst rx))
   (equal (svex-env-lookup "chip/service/done_Z" (s14-public-native-pre prior rst rx)) (nth 9 (s14-fitted-owner-row prior rst rx))))
 :hints (("Goal" :use ((:instance s14-actual-done-is-a-public-owner-row-projection (env (s14-public-native-base rst rx prior))) (:instance s14-public-native-preedge-snapshot-is-driven-by-the-fitted-equation (wire "chip/service/done_Z")))
   :in-theory (union-theories '(s14-actual-fitted-mode-cut-has-proper-widths s14-fitted-owner-row
      s14-fitted-owner-inputs-known s14-physical-owner-field s14-public-mode-pair s14-public-mode-location
       s14-public-real-front-control (:e member-equal) (:e member-eq)
      (:e s14-public-finite-width-p) (:e s14-machine-tables) (:e svex-lookup)
      (:e car) (:e cdr) car-cons cdr-cons) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
(local (defthmd s14-owner-physical-clear-is-inverted-permit
 (equal (svex-eval (s14-public-real-front-control :clear) env)
   (4vec-concat 1 (4vec-bitnot (svex-eval (s14-public-pre-contact "chip/service/n216_7") env)) 0))
 :hints (("Goal" :in-theory (e/d (s14-public-real-front-control s14-public-limit-term svex-eval svexlist-eval svex-apply)
         (s14-public-pre-contact)) :do-not-induct t))))
(defthmd s14-real-clock-clear-matches-packed-ownership
 (implies (and (bitp rst) (bitp rx) (s14-fitted-owner-inputs-known prior rst rx))
   (equal (4vec-concat 1 (4vec-bitnot (svex-env-lookup "chip/service/n216_7" (s14-public-native-pre prior rst rx))) 0) (nth 7 (s14-fitted-owner-row prior rst rx))))
 :hints (("Goal" :use ((:instance s14-actual-clear-is-a-public-owner-row-projection (env (s14-public-native-base rst rx prior))) (:instance s14-public-native-preedge-snapshot-is-driven-by-the-fitted-equation (wire "chip/service/n216_7")) (:instance s14-owner-physical-clear-is-inverted-permit (env (s14-public-native-base rst rx prior))))
   :in-theory (union-theories '(s14-actual-fitted-mode-cut-has-proper-widths s14-fitted-owner-row
      s14-fitted-owner-inputs-known s14-physical-owner-field s14-public-mode-pair s14-public-mode-location
      s14-owner-physical-clear-is-inverted-permit  (:e member-equal) (:e member-eq)
      (:e s14-public-finite-width-p) (:e s14-machine-tables) (:e svex-lookup)
      (:e car) (:e cdr) car-cons cdr-cons) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
(defthmd s14-real-clock-respond-matches-packed-ownership
 (implies (and (bitp rst) (bitp rx) (s14-fitted-owner-inputs-known prior rst rx))
   (equal (svex-env-lookup "chip/service/respond" (s14-public-native-pre prior rst rx)) (nth 8 (s14-fitted-owner-row prior rst rx))))
 :hints (("Goal" :use ((:instance s14-actual-respond-is-a-public-owner-row-projection (env (s14-public-native-base rst rx prior))) (:instance s14-public-native-preedge-snapshot-is-driven-by-the-fitted-equation (wire "chip/service/respond")))
   :in-theory (union-theories '(s14-actual-fitted-mode-cut-has-proper-widths s14-fitted-owner-row
      s14-fitted-owner-inputs-known s14-physical-owner-field s14-public-mode-pair s14-public-mode-location
       s14-public-real-front-control (:e member-equal) (:e member-eq)
      (:e s14-public-finite-width-p) (:e s14-machine-tables) (:e svex-lookup)
      (:e car) (:e cdr) car-cons cdr-cons) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
(defthmd s14-real-clock-tape-read-matches-packed-ownership
 (implies (and (bitp rst) (bitp rx) (s14-fitted-owner-inputs-known prior rst rx))
   (equal (svex-env-lookup "chip/service/tape_read_Z" (s14-public-native-pre prior rst rx)) (nth 13 (s14-fitted-owner-row prior rst rx))))
 :hints (("Goal" :use ((:instance s14-actual-tape-read-is-a-public-owner-row-projection (env (s14-public-native-base rst rx prior))) (:instance s14-public-native-preedge-snapshot-is-driven-by-the-fitted-equation (wire "chip/service/tape_read_Z")))
   :in-theory (union-theories '(s14-actual-fitted-mode-cut-has-proper-widths s14-fitted-owner-row
      s14-fitted-owner-inputs-known s14-physical-owner-field s14-public-mode-pair s14-public-mode-location
       s14-public-real-front-control (:e member-equal) (:e member-eq)
      (:e s14-public-finite-width-p) (:e s14-machine-tables) (:e svex-lookup)
      (:e car) (:e cdr) car-cons cdr-cons) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
(defthmd s14-real-clock-tape-write-matches-packed-ownership
 (implies (and (bitp rst) (bitp rx) (s14-fitted-owner-inputs-known prior rst rx))
   (equal (svex-env-lookup "chip/service/n135_3" (s14-public-native-pre prior rst rx)) (nth 14 (s14-fitted-owner-row prior rst rx))))
 :hints (("Goal" :use ((:instance s14-actual-tape-write-is-a-public-owner-row-projection (env (s14-public-native-base rst rx prior))) (:instance s14-public-native-preedge-snapshot-is-driven-by-the-fitted-equation (wire "chip/service/n135_3")))
   :in-theory (union-theories '(s14-actual-fitted-mode-cut-has-proper-widths s14-fitted-owner-row
      s14-fitted-owner-inputs-known s14-physical-owner-field s14-public-mode-pair s14-public-mode-location
       s14-public-real-front-control (:e member-equal) (:e member-eq)
      (:e s14-public-finite-width-p) (:e s14-machine-tables) (:e svex-lookup)
      (:e car) (:e cdr) car-cons cdr-cons) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
(defun s14-public-busy-rise-form (new old)
 (s14-public-limit-term 1 (svex-call 'bitand (list new (svex-call 'bitnot (list old))))))
(local (defthmd s14-generic-busy-change-evaluation
 (equal (svex-eval (s14-public-busy-rise-form new old) env)
        (4vec-concat 1 (4vec-bitand (svex-eval new env) (4vec-bitnot (svex-eval old env))) 0))
 :hints (("Goal" :in-theory (enable s14-public-busy-rise-form s14-public-limit-term svex-eval svexlist-eval svex-apply)
          :do-not-induct t))))
(local (defthmd s14-physical-diagonal-busy-change
 (equal (svex-eval (s14-public-real-front-control :start) env)
   (4vec-concat 1 (4vec-bitand
        (svex-eval (s14-public-control-word '("busy" "busy_Z" 1) :high) env)
        (4vec-bitnot (svex-eval (s14-public-control-word '("busy" "busy_Z" 1) :old) env))) 0))
 :hints (("Goal" :use ((:instance s14-generic-busy-change-evaluation
        (new (s14-public-control-word '("busy" "busy_Z" 1) :high))
        (old (s14-public-control-word '("busy" "busy_Z" 1) :old))))
    :in-theory (union-theories '(s14-public-real-front-control s14-public-busy-rise-form) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(defthmd s14-real-clock-start-matches-packed-ownership
 (implies (and (bitp rst) (bitp rx) (s14-fitted-owner-inputs-known prior rst rx))
   (equal (4vec-concat 1 (4vec-bitand
            (s14-physical-owner-field :busy (s14-public-native-high prior rst rx))
            (4vec-bitnot (s14-physical-owner-field :busy (s14-public-native-base rst rx prior)))) 0)
          (nth 6 (s14-fitted-owner-row prior rst rx))))
 :hints (("Goal" :use ((:instance s14-actual-start-is-a-public-owner-row-projection (env (s14-public-native-base rst rx prior)))
      (:instance s14-public-new-field-is-the-physical-output (field '("busy" "busy_Z" 1)))
      (:instance s14-physical-diagonal-busy-change (env (s14-public-native-base rst rx prior))))
   :in-theory (union-theories '(s14-actual-fitted-mode-cut-has-proper-widths s14-fitted-owner-row
      s14-fitted-owner-inputs-known s14-physical-owner-field s14-public-mode-pair s14-public-mode-location
      (:e s14-public-finite-width-p) (:e car) (:e cdr) car-cons cdr-cons) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
