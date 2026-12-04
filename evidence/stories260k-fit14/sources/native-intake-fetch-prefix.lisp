(in-package "SV")

(include-book "native-scalar-state" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-scratch-response-word" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-reached-arithmetic-controls" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "ordinary-entry-fetch" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defun s14-intake-response-bank-p (bank)
  (or (assoc-eq bank *s14-physical-scalar-registers*)
      (assoc-eq bank acl2::*s14-scratch-layout*)))

(defun s14-intake-read-enable (bank prior rx)
  (if (assoc-eq bank *s14-physical-scalar-registers*)
      (car (s14-scalar-clock-word bank prior 1 rx))
    (s14-scratch-sampled-read-enable bank prior rx)))

(defun s14-intake-read-response (bank prior)
  (if (assoc-eq bank *s14-physical-scalar-registers*)
      (s14-scalar-actual-word bank t prior)
    (let ((row (assoc-eq bank acl2::*s14-scratch-layout*)))
      (s14-scratch-visible-word bank (caddr row) (cadddr row) nil 0 prior))))

(defun s14-intake-read-source (bank prior rx)
  (if (assoc-eq bank *s14-physical-scalar-registers*)
      (s14-scalar-actual-word bank nil prior)
    (let ((row (assoc-eq bank acl2::*s14-scratch-layout*)))
      (s14-scratch-visible-word
       bank (caddr row) (cadddr row) t
       (s14-scratch-sampled-read-address bank (caddr row) prior rx) prior))))

(defthmd s14-intake-fitted-response-captures-or-holds
  (implies (and (s14-intake-response-bank-p bank) (bitp rx)
                (bitp (s14-intake-read-enable bank prior rx)))
           (equal (s14-intake-read-response bank (s14-public-native-high prior 1 rx))
                  (if (equal (s14-intake-read-enable bank prior rx) 1)
                      (s14-intake-read-source bank prior rx)
                    (s14-intake-read-response bank prior))))
  :hints (("Goal"
           :use ((:instance s14-all-nine-scalar-stores-and-fetch-latches-on-the-real-rising-edge
                            (readp t) (rst 1))
                 s14-every-fitted-scratch-registered-word-captures-the-addressed-prior-word-or-frames)
           :in-theory (union-theories
                       '(s14-intake-response-bank-p s14-intake-read-response
                         s14-intake-read-source s14-intake-read-enable
                         s14-scalar-clock-word car-cons bitp (:e bitp) (:e booleanp)
                         (:e equal) (:e not) (:e nth))
                       (theory 'minimal-theory))
           :do-not-induct t)))

(defun s14-intake-age-two-state (prior rx0 rx1)
  (s14-public-native-high (s14-public-native-high prior 1 rx0) 1 rx1))

(defun s14-intake-prefix-p (prior rx0 rx1 rx2 pc i j k ell pos limit)
  (let ((view (list 1 0 pc 0 i j k ell pos limit))
        (middle (s14-public-native-high prior 1 rx0)))
    (and (equal (m5d-vg-cursor-view prior) view)
         (s14-progress-domain view)
         (< 2 (acl2::m5d-pc-slot pc ell pos))
         (s14-reached-arithmetic-interval-p prior (list rx0 rx1 rx2))
         (m5d-vg-healthy-contacts prior rx0)
         (m5d-vg-healthy-contacts middle rx1))))

(defthmd s14-intake-legal-released-prefix-reaches-the-actual-issue-view
  (implies (s14-intake-prefix-p prior rx0 rx1 rx2 pc i j k ell pos limit)
           (and (bitp rx0) (bitp rx1) (bitp rx2)
                (m5d-vg-uncancelled prior rx0)
                (m5d-vg-uncancelled (s14-public-native-high prior 1 rx0) rx1)
                (m5d-vg-uncancelled (s14-intake-age-two-state prior rx0 rx1) rx2)
                (equal (m5d-vg-cursor-view (s14-public-native-high prior 1 rx0))
                       (list 1 0 pc 1 i j k ell pos limit))
                (equal (m5d-vg-cursor-view (s14-intake-age-two-state prior rx0 rx1))
                       (list 1 0 pc 2 i j k ell pos limit))
                (s14-progress-domain (list 1 0 pc 2 i j k ell pos limit))))
  :hints (("Goal"
           :use ((:instance s14-reached-arithmetic-one-real-clock-advances-the-live-slot-age
                            (age 0) (rx rx0))
                 (:instance s14-reached-arithmetic-one-real-clock-advances-the-live-slot-age
                            (age 1) (rx rx1) (prior (s14-public-native-high prior 1 rx0))))
           :in-theory (union-theories
                       '(s14-intake-prefix-p s14-intake-age-two-state
                         s14-reached-arithmetic-interval-p car-cons cdr-cons
                         (:e binary-+) (:e <) (:e endp))
                       (theory 'minimal-theory))
           :do-not-induct t)))

(defun s14-intake-response-capture-p (bank phase prior rx0 rx1 source)
  (let ((middle (s14-public-native-high prior 1 rx0)))
    (and (s14-intake-response-bank-p bank)
         (bitp rx0) (bitp rx1)
         (if (equal phase 0)
             (and (equal (s14-intake-read-enable bank prior rx0) 1)
                  (equal (s14-intake-read-source bank prior rx0) source)
                  (equal (s14-intake-read-enable bank middle rx1) 0))
           (and (equal phase 1)
                (equal (s14-intake-read-enable bank middle rx1) 1)
                (equal (s14-intake-read-source bank middle rx1) source))))))

(defthmd s14-intake-either-real-fetch-retains-the-selected-response-at-issue
  (implies (s14-intake-response-capture-p bank phase prior rx0 rx1 source)
           (equal (s14-intake-read-response bank (s14-intake-age-two-state prior rx0 rx1))
                  source))
  :hints (("Goal"
           :use ((:instance s14-intake-fitted-response-captures-or-holds (rx rx0))
                 (:instance s14-intake-fitted-response-captures-or-holds
                            (prior (s14-public-native-high prior 1 rx0)) (rx rx1)))
           :in-theory (union-theories
                       '(s14-intake-response-capture-p s14-intake-age-two-state
                         (:e bitp) (:e equal))
                       (theory 'minimal-theory))
           :do-not-induct t)))

(defun s14-intake-ordinary-argument-p (bank phase prior rx0 rx1 value)
  (let ((width (s14-ordinary-source-width bank)))
    (and (posp width) (signed-byte-p width value)
         (s14-intake-response-capture-p bank phase prior rx0 rx1
                                       (loghead width value)))))

(defthmd s14-intake-original-signed-value-is-in-the-physical-age-two-response
  (implies (s14-intake-ordinary-argument-p bank phase prior rx0 rx1 value)
           (equal (logext (s14-ordinary-source-width bank)
                          (s14-intake-read-response
                           bank (s14-intake-age-two-state prior rx0 rx1)))
                  value))
  :hints (("Goal"
           :use ((:instance s14-intake-either-real-fetch-retains-the-selected-response-at-issue
                            (source (loghead (s14-ordinary-source-width bank) value))))
           :in-theory (e/d (s14-intake-ordinary-argument-p)
                           (s14-intake-response-capture-p s14-intake-read-response
                            s14-intake-age-two-state s14-ordinary-source-width
                            logext loghead signed-byte-p))
           :do-not-induct t)))
