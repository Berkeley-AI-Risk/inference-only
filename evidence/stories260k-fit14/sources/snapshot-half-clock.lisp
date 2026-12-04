(in-package "SV")
(include-book "snapshot-cones" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(defun s14-snapshot-state-env (prior rst rx)
 (list* (cons "service_rst_n" rst) (cons "uart_rx_d" rx) (append (cadddr (s14-machine-tables)) prior)))
(defun s14-snapshot-qualified-before (prior rst rx)
 (let ((env (acons "core_clk" 0 (s14-snapshot-state-env prior rst rx))))
  (with-fast-alist env (svex-alist-eval (s14-snapshot-extra-table) env))))
(defun s14-snapshot-observed-with-extra (prior rst rx)
 (mv-let (next pre) (s14-native-half-clock prior 0 rst rx nil) (declare (ignore next))
  (append pre (s14-snapshot-qualified-before prior rst rx))))
(defun s14-snapshot-pre-projection (name)
 (svex-rewrite-top (svex-compose (cdr (hons-get name (s14-snapshot-extra-table))) '(("core_clk" . 0)))))
(local (defthm s14-snapshot-raw-binding
 (implies (and (svex-alist-p xs) (hons-assoc-equal name xs))
   (equal (hons-assoc-equal name (svex-alist-eval xs env))
          (cons name (svex-eval (cdr (hons-assoc-equal name xs)) env))))
 :hints (("Goal" :induct (len xs) :in-theory (enable svex-alist-p svex-alist-eval hons-assoc-equal)))))
(local (defthm s14-snapshot-absent-after-eval
 (implies (not (hons-assoc-equal name xs)) (not (hons-assoc-equal name (svex-alist-eval xs env))))
 :hints (("Goal" :induct (len xs) :in-theory (enable svex-alist-p svex-alist-eval hons-assoc-equal)))))
(local (defthm s14-snapshot-half-clock-shared-equation
 (implies (and (s14-snapshot-agree-at-shared-names extra pre) (hons-assoc-equal name extra) (hons-assoc-equal name pre))
          (equal (cdr (hons-assoc-equal name extra)) (cdr (hons-assoc-equal name pre))))
 :hints (("Goal" :induct (len extra) :in-theory (enable s14-snapshot-agree-at-shared-names hons-assoc-equal)))))
(local (defthm s14-snapshot-original-and-new-are-well-formed
 (and (svex-alist-p (s14-snapshot-extra-table)) (svex-alist-p (cadr (s14-machine-tables)))
      (s14-snapshot-agree-at-shared-names (s14-snapshot-extra-table) (cadr (s14-machine-tables))))))
(local (defthm s14-snapshot-low-clock-constant-in-env
 (equal (svex-alist-eval '(("core_clk" . 0)) env) '(("core_clk" . 0)))
 :hints (("Goal" :in-theory (enable svex-alist-eval svex-eval)))))
(local (defthm s14-snapshot-wire-append-original
 (equal (hons-assoc-equal name (append x y))
        (or (hons-assoc-equal name x) (hons-assoc-equal name y)))
 :hints (("Goal" :induct (len x) :in-theory (enable hons-assoc-equal)))))
(defthmd s14-every-qualified-native-strobe-or-address-is-its-board-half-clock-value
 (implies (hons-assoc-equal name (s14-snapshot-extra-table))
   (equal (cdr (hons-assoc-equal name (s14-snapshot-observed-with-extra prior rst rx)))
          (svex-eval (s14-snapshot-pre-projection name) (s14-snapshot-state-env prior rst rx))))
 :hints (("Goal" :cases ((hons-assoc-equal name (cadr (s14-machine-tables))))
        :use ((:instance s14-snapshot-half-clock-shared-equation
                     (extra (s14-snapshot-extra-table)) (pre (cadr (s14-machine-tables)))))
        :in-theory (union-theories '(s14-snapshot-observed-with-extra s14-snapshot-qualified-before
   s14-snapshot-state-env s14-snapshot-pre-projection s14-native-half-clock s14-snapshot-wire-append-original
   s14-snapshot-raw-binding s14-snapshot-absent-after-eval s14-snapshot-original-and-new-are-well-formed
   s14-snapshot-low-clock-constant-in-env svex-eval-of-svex-compose svex-rewrite-top-correct
   acons hons-get car-cons cdr-cons binary-append mv-nth (:e mv-nth) (:e zp) (:e car) (:e cdr) (:e consp) (:e equal))
   (theory 'minimal-theory))
        :do-not-induct t)))
(defthmd s14-observer-contact-projection-uses-the-original-signed-board-sample
 (implies (and (hons-assoc-equal name (s14-snapshot-extra-table))
               (hons-assoc-equal name (cadr (s14-machine-tables))))
   (equal (cdr (hons-assoc-equal name (mv-nth 1 (s14-native-half-clock prior 0 rst rx nil))))
          (svex-eval (s14-snapshot-pre-projection name) (s14-snapshot-state-env prior rst rx))))
 :hints (("Goal" :use s14-every-qualified-native-strobe-or-address-is-its-board-half-clock-value
    :in-theory (union-theories '(s14-snapshot-observed-with-extra s14-native-half-clock
   s14-snapshot-wire-append-original s14-snapshot-raw-binding s14-snapshot-original-and-new-are-well-formed
   acons hons-get car-cons cdr-cons mv-nth (:e mv-nth) (:e zp) (:e car) (:e cdr) (:e consp) (:e equal))
   (theory 'minimal-theory)) :do-not-induct t)))
