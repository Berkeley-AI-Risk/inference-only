(in-package "SV")
(include-book "source-pre-head-cache-plane-step"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-an-integer-four-state-value-requires-a-bound-key
  (implies (integerp (svex-env-lookup key config))
    (svex-env-boundp key config))
  :hints (("Goal" :in-theory (enable svex-env-lookup svex-env-boundp)))))

(local (defthm s03-looking-up-a-configured-mode-passes-an-unrelated-pin
  (implies (and (svar-p key) (not (equal key pin)))
    (equal (svex-env-lookup key (cons (cons pin value) env))
           (svex-env-lookup key env)))
  :hints (("Goal" :in-theory (enable svex-env-lookup svex-env-fix)))))

(local (defthmd s03-configured-modes-survive-unrelated-pins-and-the-saved-state
  (implies (and (s260-binding-agrees-p modes config)
                (not (member-equal "rst_n" (strip-cars modes)))
                (not (member-equal "uart_rx" (strip-cars modes))))
    (s260-binding-agrees-p modes
      (list* (cons "rst_n" rst) (cons "uart_rx" rx) (append config saved))))
  :hints (("Goal"
           :induct (s260-binding-agrees-p modes config)
           :in-theory (enable s260-binding-agrees-p strip-cars member-equal
                              svex-env-lookup-of-append
                              s03-an-integer-four-state-value-requires-a-bound-key)))))

(local (defund s03-cache-plane-modes-are-in-fixed-configuration-p (prefix)
  (let ((modes (s03-cache-plane-operating-modes prefix)))
    (and (s260-binding-agrees-p modes (s03-source-config (s260-source-configuration)))
         (not (member-equal "rst_n" (strip-cars modes)))
         (not (member-equal "uart_rx" (strip-cars modes)))))))

(local (defun s03-all-cache-plane-modes-are-in-fixed-configuration-p (prefixes)
  (if (endp prefixes) t
    (and (s03-cache-plane-modes-are-in-fixed-configuration-p (car prefixes))
         (s03-all-cache-plane-modes-are-in-fixed-configuration-p (cdr prefixes))))))

(local (defthmd s03-the-fixed-fit03-configuration-selects-all-cache-plane-modes
  (s03-all-cache-plane-modes-are-in-fixed-configuration-p (s260-cache-planes))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-all-cache-plane-modes-are-in-fixed-configuration-p)
                                        (:e s260-cache-planes))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-a-checked-cache-plane-has-its-fixed-modes
  (implies (and (member-equal prefix prefixes)
                (s03-all-cache-plane-modes-are-in-fixed-configuration-p prefixes))
    (s03-cache-plane-modes-are-in-fixed-configuration-p prefix))
  :hints (("Goal" :induct (s03-all-cache-plane-modes-are-in-fixed-configuration-p prefixes)
           :in-theory (union-theories '(s03-all-cache-plane-modes-are-in-fixed-configuration-p member-equal endp)
                                      (theory 'minimal-theory))))))

(defthmd s03-the-physical-cache-plane-edge-has-the-released-memory-modes
  (implies (member-equal prefix (s260-cache-planes))
    (s260-binding-agrees-p (s03-cache-plane-operating-modes prefix)
      (s03-source-edge-environment prior pins (s260-source-configuration))))
  :hints (("Goal"
           :use (s03-the-fixed-fit03-configuration-selects-all-cache-plane-modes
                 (:instance s03-a-checked-cache-plane-has-its-fixed-modes (prefixes (s260-cache-planes)))
                 (:instance s03-configured-modes-survive-unrelated-pins-and-the-saved-state
                            (modes (s03-cache-plane-operating-modes prefix))
                            (config (s03-source-config (s260-source-configuration)))
                            (rst (car pins)) (rx (cadr pins))
                            (saved (svex-env-extract (svex-alist-keys (car *s03-machine*)) prior))))
           :in-theory (union-theories '(s03-cache-plane-modes-are-in-fixed-configuration-p
                                        s03-source-edge-environment (:e svex-alist-keys))
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(defthm stories260k-fit03-each-configured-cache-plane-reads-the-prior-bit-and-frames-every-other-address
  (b* ((env (s03-source-edge-environment prior pins (s260-source-configuration)))
       (out (svexlist-eval (s03-cache-plane-output-equations prefix) env)))
    (implies (and (member-equal prefix (s260-cache-planes))
                  (equal (svexlist-eval (s03-cache-plane-input-equations prefix) env)
                         (list we re wa ra d q ram))
                  (bitp we) (bitp re) (4vec-p d) (4vec-p q) (4vec-p ram) (unsigned-byte-p 14 idx)
                  (implies (eql we 1) (unsigned-byte-p 14 wa))
                  (implies (eql re 1) (unsigned-byte-p 14 ra)))
      (and (equal (4vec-part-select idx 1 (car out))
                  (if (and (equal we 1) (equal idx wa))
                      (4vec-part-select 0 1 d)
                    (4vec-part-select idx 1 ram)))
           (equal (4vec-part-select 0 1 (cadr out)) (s260-plane-read-bit re ra q ram)))))
  :hints (("Goal"
           :use (s03-the-physical-cache-plane-edge-has-the-released-memory-modes
                 (:instance stories260k-fit03-the-actual-configured-cache-plane-clock-follows-the-reference-read-and-write-equations
                            (env (s03-source-edge-environment prior pins (s260-source-configuration))))
                 s260-plane-state-from-input-values s260-cache-bit-frame)
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))
  :rule-classes nil)
