(in-package "SV")
(include-book "source-pre-head-cache-plane-step"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s03-cache-read-selector-path (bank)
  (if (eq bank :kc) '("core" . "kc_selected") '("core" . "vc_selected")))

(defund s03-cache-read-data-path (bank)
  (if (eq bank :kc) '("core" . "kc_q") '("core" . "vc_q")))

(defun s03-cache-read-half-q-equations (bank half bit count)
  (if (zp count) nil
    (let* ((unit (if (eq bank :kc) "kc_mem_bank" "vc_mem_bank"))
           (prefix (s260-plane-path unit half (nfix bit)))
           (paths (s260-child-paths prefix '("bp_reg_sync"))))
      (cons (car (s03-cache-plane-clock-equations nil paths))
            (s03-cache-read-half-q-equations bank half (1+ (nfix bit)) (1- count))))))

(defun s03-cache-read-reassemble-equation (planes)
  (if (endp planes) 0
    (svex-call 'concat (list 1 (car planes) (s03-cache-read-reassemble-equation (cdr planes))))))

(defun s03-cache-read-reassemble-word (words)
  (if (endp words) 0
    (4vec-concat 1 (car words) (s03-cache-read-reassemble-word (cdr words)))))

(defthmd s03-the-cache-plane-reassembly-equation-concatenates-the-registered-bits
  (equal (svex-eval (s03-cache-read-reassemble-equation planes) env)
         (s03-cache-read-reassemble-word (svexlist-eval planes env)))
  :hints (("Goal" :induct (s03-cache-read-reassemble-equation planes)
           :in-theory (e/d (s03-cache-read-reassemble-equation s03-cache-read-reassemble-word
                            svex-eval-when-fncall svex-apply svexlist-eval)
                           (svex-eval svexlist-eval-of-cons 4vec-concat)))))

(defund s03-cache-read-mux-equation (bank)
  (let ((sel (car (s03-work-low-equations (list (s03-cache-read-selector-path bank)))))
        (low (s03-cache-read-reassemble-equation (s03-cache-read-half-q-equations bank 0 0 16)))
        (high (s03-cache-read-reassemble-equation (s03-cache-read-half-q-equations bank 1 0 16))))
    (svex-call 'concat
      (list 16
        (svex-call 'partsel
          (list (svex-call '* (list 16 (svex-call 'b- (list 1 sel)))) 16
                (svex-call 'concat (list 32 (svex-call 'concat (list 16 high low)) '(-1 . 0)))))
        0))))

(local (defthmd s03-the-compiled-cache-word-output-is-assembled-from-its-registered-planes
  (implies (member-equal bank '(:kc :vc))
    (s03-composed-core-term-lists-match-p
      (s03-work-low-equations (list (s03-cache-read-data-path bank)))
      (list (s03-cache-read-mux-equation bank))))
  :hints (("Goal"
           :cases ((eq bank :kc))
           :in-theory (union-theories '(s03-cache-read-mux-equation s03-cache-read-data-path
                                        s03-cache-read-selector-path member-equal (:e eq) (:e equal)
                                        (:e s03-work-low-equations)
                                        (:e s03-cache-read-half-q-equations)
                                        (:e s03-cache-read-reassemble-equation) (:e svex-call)
                                        (:e s03-composed-core-term-lists-match-p))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-cache-word-output-and-selector-are-known-work-contacts
  (and (s03-known-measured-paths-p (list (s03-cache-read-selector-path bank)) *s03-work-probe-equations*)
       (s03-known-measured-paths-p (list (s03-cache-read-data-path bank)) *s03-work-probe-equations*))
  :hints (("Goal" :cases ((eq bank :kc))
           :in-theory (union-theories '(s03-cache-read-selector-path s03-cache-read-data-path
                                        (:e eq) (:e equal) (:e s03-known-measured-paths-p))
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-the-measured-cache-word-output-is-the-addressed-half-of-the-registered-bit-planes
  (b* (((mv & pre &) (s03-work-edge env)))
    (implies (member-equal bank '(:kc :vc))
      (equal (s03-measured-paths (list (s03-cache-read-data-path bank)) pre)
             (list (svex-eval (s03-cache-read-mux-equation bank) env)))))
  :hints (("Goal"
           :use (s03-the-compiled-cache-word-output-is-assembled-from-its-registered-planes
                 s03-the-cache-word-output-and-selector-are-known-work-contacts
                 (:instance s03-composed-core-term-list-comparison-denotes-equal-four-state-values
                            (as (s03-work-low-equations (list (s03-cache-read-data-path bank))))
                            (bs (list (s03-cache-read-mux-equation bank))))
                 (:instance s03-work-low-equations-denote-the-expanded-pre-probes
                            (paths (list (s03-cache-read-data-path bank)))))
           :in-theory (union-theories '(svexlist-eval-of-cons svexlist-eval-nil) (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
