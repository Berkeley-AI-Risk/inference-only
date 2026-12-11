(in-package "SV")
(include-book "source-pre-head-scratch-bounds"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-execution-ports"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defund s03-pre-head-cache-controls (bank pre)
  (let ((name (if (eq bank :kc) "kc" "vc")))
    (take 4 (cdr (s260-port-values (s260-array-port-paths name) pre)))))

(defund s03-pre-head-cache-reference-address (bank time lane ell)
  (s14-flat-address (list bank ell time lane)))

(local (defthmd s03-a-cache-port-field-is-read-from-its-measured-projection
  (implies (member-equal path paths)
    (equal (s03-field-of-ordered-observation path paths (s03-measured-paths paths pre))
           (svex-env-lookup (make-svar :name path) pre)))
  :hints (("Goal"
           :induct (s03-measured-paths paths pre)
           :in-theory (e/d (s03-field-of-ordered-observation s03-measured-paths member-equal)
                           (svex-env-lookup))))))

(local (defthmd s03-both-cache-banks-use-the-checked-strobe-and-address-vectors
  (let ((name (if (eq bank :kc) "kc" "vc")))
    (b* (((list & re ra we wa &) (s260-array-port-paths name)))
      (and (member-equal re *s03-pre-head-bank-strobe-paths*)
           (member-equal we *s03-pre-head-bank-strobe-paths*)
           (member-equal ra (s03-pre-head-measured-address-paths))
           (member-equal wa (s03-pre-head-measured-address-paths))
           (equal (s03-pre-head-cache-controls bank pre)
                  (list (svex-env-lookup (make-svar :name re) pre)
                        (svex-env-lookup (make-svar :name ra) pre)
                        (svex-env-lookup (make-svar :name we) pre)
                        (svex-env-lookup (make-svar :name wa) pre))))))
  :hints (("Goal"
           :cases ((eq bank :kc))
           :in-theory (e/d (s03-pre-head-cache-controls s260-port-values s260-array-port-paths
                            (:e s260-array-fields) (:e s260-child-paths) take nth member-equal
                            (:e s03-pre-head-measured-address-paths))
                           (svex-env-lookup))))))

(local (defthmd s03-the-measured-cache-controls-are-the-selected-fields-in-the-reference-vectors
  (let* ((pre (mv-nth 1 (s03-work-edge env)))
         (name (if (eq bank :kc) "kc" "vc"))
         (flags (take *s03-pre-head-bank-strobe-count*
                      (s260-real-bank-flags *s14-model-banks* (s14-contract-flags pc age 1 retire))))
         (addresses (svexlist-eval (s03-pre-head-reference-address-words pc) (s03-pre-head-address-bindings pre))))
    (implies (and (equal (s03-measured-paths *s03-pre-head-bank-strobe-paths* pre) flags)
                  (equal (s03-measured-paths (s03-pre-head-measured-address-paths) pre) addresses))
      (equal (s03-pre-head-cache-controls bank pre)
             (s03-pre-head-ordinary-scratch-controls (list name) pc age 1 retire
               (s03-pre-head-address-bindings pre)))))
  :hints (("Goal"
           :cases ((eq bank :kc))
           :use ((:instance s03-both-cache-banks-use-the-checked-strobe-and-address-vectors
                            (pre (mv-nth 1 (s03-work-edge env))))
                 (:instance s03-a-cache-port-field-is-read-from-its-measured-projection
                            (path (nth 1 (s260-array-port-paths (if (eq bank :kc) "kc" "vc"))))
                            (paths *s03-pre-head-bank-strobe-paths*) (pre (mv-nth 1 (s03-work-edge env))))
                 (:instance s03-a-cache-port-field-is-read-from-its-measured-projection
                            (path (nth 2 (s260-array-port-paths (if (eq bank :kc) "kc" "vc"))))
                            (paths (s03-pre-head-measured-address-paths)) (pre (mv-nth 1 (s03-work-edge env))))
                 (:instance s03-a-cache-port-field-is-read-from-its-measured-projection
                            (path (nth 3 (s260-array-port-paths (if (eq bank :kc) "kc" "vc"))))
                            (paths *s03-pre-head-bank-strobe-paths*) (pre (mv-nth 1 (s03-work-edge env))))
                 (:instance s03-a-cache-port-field-is-read-from-its-measured-projection
                            (path (nth 4 (s260-array-port-paths (if (eq bank :kc) "kc" "vc"))))
                            (paths (s03-pre-head-measured-address-paths)) (pre (mv-nth 1 (s03-work-edge env)))))
           :in-theory (union-theories '(s03-pre-head-ordinary-scratch-controls nth
                                        car-cons cdr-cons cons-equal (:e zp) (:e binary-+)
                                        (:e s260-array-port-paths) (:e s03-pre-head-measured-address-paths)
                                        (:e member-equal) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defund s03-cache-reference-controls-match-site-p (bank pc age i j k ell pos retire bindings)
  (b* ((name (if (eq bank :kc) "kc" "vc"))
       ((list re ra we wa)
        (s03-pre-head-ordinary-scratch-controls (list name) pc age 1 retire bindings))
       (read-site (if (eq bank :kc) 43 51))
       (write-site (if (eq bank :kc) 38 39))
       (coord (+ (* 8 (logtail 1 i)) k)))
    (and (equal re (if (and (equal pc read-site) (equal age 0)) 1 0))
         (equal we (if (equal pc write-site) retire 0))
         (implies (equal re 1)
           (and (unsigned-byte-p 15 ra) (< ra 20480)
                (equal ra (s03-pre-head-cache-reference-address bank j coord ell))))
         (implies (equal we 1)
           (and (unsigned-byte-p 15 wa) (< wa 20480)
                (equal wa (s03-pre-head-cache-reference-address bank pos i ell))))))))

(local (defun s03-cache-control-site-events (count)
  (if (zp count) nil
    (let* ((site (1- count))
           (check (acl2::packn-pos (list 's03-cache-controls-at- site) 's03-cache-control-site-events))
           (bound (acl2::packn-pos (list 's03-cache-controls-below- count) 's03-cache-control-site-events))
           (prior (acl2::packn-pos (list 's03-cache-controls-below- site) 's03-cache-control-site-events)))
      (list*
       `(local (defthm ,bound
          (implies (and (natp pc) (< pc ,count) (bitp retire)
                        (s14-progress-domain (list 1 0 pc age i j k ell pos limit)))
            (and (s03-cache-reference-controls-match-site-p :kc pc age i j k ell pos retire
                   (s03-reference-scratch-address-environment pc i j k ell pos token arg0))
                 (s03-cache-reference-controls-match-site-p :vc pc age i j k ell pos retire
                   (s03-reference-scratch-address-environment pc i j k ell pos token arg0))))
          :hints (("Goal"
                   :cases ((equal pc ,site))
                   :use (,check ,@(if (zp site) nil (list prior)))
                   :in-theory (union-theories '(natp (:e <)) (theory 'minimal-theory))
                   :do-not-induct t))
          :rule-classes nil))
       `(local (fgl::def-fgl-thm ,check
          (implies (and (bitp retire) (s14-progress-domain (list 1 0 ,site age i j k ell pos limit)))
            (and (s03-cache-reference-controls-match-site-p :kc ,site age i j k ell pos retire
                   (s03-reference-scratch-address-environment ,site i j k ell pos token arg0))
                 (s03-cache-reference-controls-match-site-p :vc ,site age i j k ell pos retire
                   (s03-reference-scratch-address-environment ,site i j k ell pos token arg0))))
          :rule-classes nil))
       (s03-cache-control-site-events site))))))

(make-event (cons 'progn (reverse (s03-cache-control-site-events 98))))

(local (defthmd s03-the-cache-clock-observes-its-saved-cursor-and-strobe-inputs
  (b* (((mv & pre &) (s03-work-edge (s03-source-edge-environment prior pin common))))
    (implies (and (equal (s03-pre-head-saved-cursor prior) (list 1 0 pc age i j k ell pos limit))
                  (equal (s03-measured-paths *s03-head-memory-control-input-paths* pre)
                         (list pc age i j 1 retire)))
      (and (equal (s03-measured-paths *s03-pre-head-bank-strobe-input-paths* pre) (list pc age 1 retire))
           (equal (s03-pre-head-address-bindings pre)
                  (s03-reference-scratch-address-environment pc i j k ell pos
                    (s03-head-contact "token_operand" pre) (s03-head-contact "arg0" pre))))))
  :hints (("Goal"
           :use ((:instance s03-the-full-core-cursor-ports-read-the-saved-state-before-and-after-the-edge (pins pin)))
           :in-theory (e/d (s03-pre-head-address-bindings s03-reference-scratch-address-environment
                            s03-measured-paths s03-head-contact (:e s260-address-input-paths))
                           (svex-env-lookup s03-work-edge s03-source-edge-environment mv-nth))
           :do-not-induct t))))

(defthm stories260k-fit03-the-released-pre-head-cache-ports-read-and-write-exactly-the-decoded-sites-and-addresses
  (b* (((mv & pre &) (s03-work-edge (s03-source-edge-environment prior pin common)))
       ((list re ra we wa) (s03-pre-head-cache-controls bank pre))
       (cursor (list 1 0 pc age i j k ell pos limit))
       (op (car (s14-progress-decode pc pos)))
       (retire (if (equal age (if (member-equal op '(9 11)) 127 7)) 1 0))
       (read-site (if (eq bank :kc) 43 51))
       (write-site (if (eq bank :kc) 38 39))
       (coord (+ (* 8 (logtail 1 i)) k)))
    (implies (and (member-equal bank '(:kc :vc)) (s14-progress-domain cursor)
                  (equal (s03-pre-head-saved-cursor prior) cursor) (natp pc) (< pc 98)
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0))
      (and (equal re (if (and (equal pc read-site) (equal age 0)) 1 0))
           (equal we (if (equal pc write-site) retire 0))
           (implies (equal re 1)
             (and (unsigned-byte-p 15 ra) (< ra 20480)
                  (equal ra (s03-pre-head-cache-reference-address bank j coord ell))))
           (implies (equal we 1)
             (and (unsigned-byte-p 15 wa) (< wa 20480)
                  (equal wa (s03-pre-head-cache-reference-address bank pos i ell)))))))
  :hints (("Goal"
           :cases ((eq bank :kc))
           :use (stories260k-fit03-every-released-live-pre-head-clock-exposes-its-decoded-operation-and-actual-execution-contacts
                 (:instance s03-the-cache-clock-observes-its-saved-cursor-and-strobe-inputs
                            (retire (if (equal age (if (member-equal (car (s14-progress-decode pc pos)) '(9 11)) 127 7)) 1 0)))
                 (:instance stories260k-fit03-the-measured-pre-head-memory-strobes-are-the-reference-instructions-read-and-write-flags
                            (env (s03-source-edge-environment prior pin common))
                            (live 1) (store (if (equal age (if (member-equal (car (s14-progress-decode pc pos)) '(9 11)) 127 7)) 1 0)))
                 (:instance stories260k-fit03-the-pre-head-weight-tape-and-scratch-addresses-implement-the-checked-reference-table
                            (env (s03-source-edge-environment prior pin common)))
                 (:instance s03-the-measured-cache-controls-are-the-selected-fields-in-the-reference-vectors
                            (env (s03-source-edge-environment prior pin common))
                            (retire (if (equal age (if (member-equal (car (s14-progress-decode pc pos)) '(9 11)) 127 7)) 1 0)))
                 (:instance s03-cache-controls-below-98
                            (retire (if (equal age (if (member-equal (car (s14-progress-decode pc pos)) '(9 11)) 127 7)) 1 0))
                            (token (s03-head-contact "token_operand" (mv-nth 1 (s03-work-edge
                                     (s03-source-edge-environment prior pin common)))))
                            (arg0 (s03-head-contact "arg0" (mv-nth 1 (s03-work-edge
                                    (s03-source-edge-environment prior pin common)))))))
           :in-theory (union-theories '(s03-cache-reference-controls-match-site-p member-equal (:e bitp)
                                        (:e equal) nth car-cons cdr-cons (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
