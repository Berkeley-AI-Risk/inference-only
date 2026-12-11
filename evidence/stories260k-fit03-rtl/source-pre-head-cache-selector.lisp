(in-package "SV")
(include-book "source-post-probe-cut"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-saved-contact-carry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-scratch-words" :dir :fit14-greedy-rtl
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s03-cache-selector-paths (bank)
  (if (eq bank :kc)
      '(("core" . "kc_re") ("core" . "kc_ra") ("core" . "kc_selected"))
    '(("core" . "vc_re") ("core" . "vc_ra") ("core" . "vc_selected"))))

(defund s03-cache-selector-saved (bank saved)
  (car (svexlist-eval (s03-work-low-equations (last (s03-cache-selector-paths bank))) saved)))

(defconst *s03-cache-selector-inputs* '("read" "address" "selected"))
(defconst *s03-cache-selector-step*
  '((?* (concat 1 "read" 0) (partsel 14 1 "address") (concat 1 "selected" 0))))

(local (defthmd s03-the-measured-cache-selectors-follow-the-reference-read-enable-and-half
  (let* ((inputs (s03-cache-selector-paths bank))
         (selectors (last inputs)))
    (and (s03-contact-saved-state-check-p selectors)
         (s03-post-probe-cut-p *s03-cache-selector-inputs* inputs selectors *s03-cache-selector-step*)))
  :hints (("Goal"
           :cases ((eq bank :kc))
           :in-theory (union-theories '(s03-cache-selector-paths (:e eq) (:e equal) (:e last)
                                        (:e s03-contact-saved-state-check-p) (:e s03-post-probe-cut-p))
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-the-physical-cache-selector-captures-the-enabled-read-address-half
  (b* (((mv next pre post) (s03-work-edge (s03-source-edge-environment prior pins common)))
       (paths (s03-cache-selector-paths bank))
       ((list re ra sel) (s03-measured-paths paths pre)))
    (and (equal (s03-cache-selector-saved bank prior) sel)
         (equal (s03-cache-selector-saved bank next) (car (s03-measured-paths (last paths) post)))
         (implies (bitp re)
           (equal (s03-cache-selector-saved bank next)
                  (if (equal re 1) (4vec-part-select 14 1 ra) (4vec-concat 1 sel 0))))))
  :hints (("Goal"
           :use (s03-the-measured-cache-selectors-follow-the-reference-read-enable-and-half
                 (:instance s03-a-checked-contact-projection-reads-prior-and-next-saved-state
                            (paths (last (s03-cache-selector-paths bank))))
                 (:instance s03-checked-post-probe-cut-evaluates-the-observed-inputs-on-the-actual-clock
                            (env (s03-source-edge-environment prior pins common))
                            (locals *s03-cache-selector-inputs*) (inputs (s03-cache-selector-paths bank))
                            (outputs (last (s03-cache-selector-paths bank))) (expressions *s03-cache-selector-step*)))
           :cases ((eq bank :kc))
           :in-theory (e/d (s03-cache-selector-saved s03-cache-selector-paths s03-measured-paths
                            svexlist-eval svex-eval svex-apply svex-env-lookup svex-env-fastlookup
                            s260-two-state-enable s260-choice-constant)
                           (s03-work-edge s03-source-edge-environment s03-work-low-equations
                            4vec-concat 4vec-part-select mv-nth))
           :do-not-induct t))
  :rule-classes nil)
