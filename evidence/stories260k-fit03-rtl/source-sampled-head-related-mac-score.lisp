(in-package "SV")
(include-book "source-sampled-head-mac-score-step"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-head-mac-score-step"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "kestrel/arithmetic-light/floor" :dir :system))
(local (include-book "kestrel/arithmetic-light/mod" :dir :system))

(defund s03-related-mac-score-maximum-p (prior reference)
  (or (< (acl2::tp-get :index reference) 64)
      (let ((maximum (cadddr (s03-service-sampler-state prior))))
        (and (unsigned-byte-p 40 maximum)
             (equal (logext 40 maximum) (acl2::tp-get :maximum reference))))))

(local (defthmd s03-a-reference-index-in-the-first-row-has-its-original-column
  (implies (and (natp index) (< index 64))
    (and (equal (floor index 64) 0) (equal (mod index 64) index)))
  :hints (("Goal"
           :use ((:instance acl2::floor-when-< (acl2::i index) (acl2::j 64))
                 (:instance acl2::mod-when-< (acl2::x index) (acl2::y 64)))
           :in-theory (disable acl2::floor-when-< acl2::mod-when-<)
           :do-not-induct t))))

(local (defthmd s03-an-observed-mac-clock-saves-the-real-configured-state
  (equal (mv-nth 0 (s03-observe-sampled-source-edge prior pin edge ghost))
         (mv-nth 0 (s03-configured-source-edge prior pin (s260-source-configuration))))
  :hints (("Goal"
           :use ((:instance s03-each-sampled-source-observer-record-contains-the-measured-post-edge-tx (pins pin))
                 (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor
                            (pins pin) (common (s260-source-configuration))))
           :in-theory (union-theories '(s03-trained-work-edge) (theory 'minimal-theory))
           :do-not-induct t))))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (common '(s260-source-configuration))
       (index '(acl2::tp-get :index reference)) (age '(acl2::tp-get :age reference))
       (row `(floor ,index 64)) (col `(mod ,index 64)) (store `(and (equal ,age 7) (equal ,col 63)))
       (source-next '(mv-nth 0 (s03-observe-sampled-source-edge prior pin edge ghost)))
       (reference-next `(mv-nth 0 (acl2::ts-cycle pin edge ,rom reference)))
       (core-next `(mv-nth 0 (acl2::ts-core-clock ,rom reference)))
       (ram '(acl2::tp-get :ram reference)) (tape '(acl2::tp-get :tape reference))
       (dot `(acl2::tp-read (list :logit ,row) ,ram ,rom ,tape))
       (weight `(acl2::tp-read (list :rom :emb 0 ,row ,col) ,ram ,rom ,tape))
       (activation `(acl2::tp-read (list :n ,col) ,ram ,rom ,tape))
       (value `(+ ,dot (* ,weight ,activation)))
       (raw '(nth 7 (s03-physical-head-mac-registers prior)))
       (effects `(s03-sampler-observed-score-effects prior pin ,common (acl2::tp-get :owner reference)))
       (base `((s03-related-live-head-observer-state-p prior pos ghost reference tx-cursor)
               (acl2::s03-reference-logit-pin-state-p ,rom pos reference)
               (acl2::tp-pins-p (list pin)) (equal (car pin) 1)
               (not (acl2::s03-sampled-reference-receives-clear-p reference))
               (s03-related-mac-score-maximum-p prior reference))))
    `(progn
       (local (defthmd s03-a-mac-with-no-score-preserves-the-first-row-max-exemption
         (implies (and (acl2::s03-reference-logit-pin-state-p ,rom pos reference)
                       (equal (car pin) 1) (not (acl2::s03-sampled-reference-receives-clear-p reference))
                       (not ,store) (< ,index 64))
           (< (acl2::tp-get :index ,reference-next) 64))
         :hints (("Goal"
                  :use ((:instance acl2::s03-an-actual-released-reference-mac-clock-advances-the-exact-age-and-slot
                                   (acl2::pins pin) (acl2::edge edge) (acl2::rom ,rom) (acl2::pos pos) (acl2::s reference))
                        (:instance s03-a-reference-index-in-the-first-row-has-its-original-column (index ,index)))
                  :in-theory (union-theories '(acl2::s03-reference-logit-pin-state-p unsigned-byte-p integer-range-p natp
                                               (:e <) (:e equal) (:e binary-+) (:e expt))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-released-related-mac-clocks-match-the-score-effects-and-preserve-the-signed-maximum
         (implies (and ,@base
                       (implies ,store (and (unsigned-byte-p 64 ,raw) (signed-byte-p 40 ,value)
                                           (equal (loghead 40 ,raw) (loghead 40 ,value)))))
           (and (equal ,effects
                       (if ,store
                           (list (list :score-store (acl2::tp-get :owner reference) ,row ,value)
                                 (list :score-maximum (acl2::tp-get :owner reference) ,row ,value
                                       (acl2::tp-get :maximum ,core-next)))
                         nil))
                (s03-related-mac-score-maximum-p ,source-next ,reference-next)))
         :hints (("Goal"
                  :use (s03-an-observed-mac-clock-saves-the-real-configured-state
                        s03-a-mac-with-no-score-preserves-the-first-row-max-exemption
                        (:instance s03-a-reference-index-in-the-first-row-has-its-original-column (index ,index))
                        (:instance acl2::s03-the-actual-released-reference-mac-clock-stores-the-final-column-score-and-maximum
                                   (acl2::pins pin) (acl2::edge edge) (acl2::rom ,rom) (acl2::pos pos) (acl2::s reference)
                                   (acl2::probe 0))
                        stories260k-fit03-nonfinal-column-mac-clocks-hold-the-idle-sampler-and-emit-no-score-effects
                        (:instance stories260k-fit03-a-final-column-mac-clock-observes-the-exact-score-and-next-signed-maximum
                                   (value ,value)))
                  :in-theory (union-theories '(s03-related-mac-score-maximum-p acl2::s03-reference-logit-pin-state-p
                                               unsigned-byte-p integer-range-p natp (:e expt) (:e equal))
                                             (theory 'minimal-theory))
                  :cases (,store)
                  :do-not '(preprocess)
                  :do-not-induct t))))))
