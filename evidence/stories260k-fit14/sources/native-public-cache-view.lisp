(in-package "SV")
(include-book "service-mode" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))
; Only the low seven cached bits occur in the fitted circuit. At the full
; context sentinel the eighth is recoverable from the eight-bit length.
(defun s14-public-cache-view (length low-seven)
 (logior (if (eql length 129) 128 0) (loghead 7 low-seven)))
(fgl::def-fgl-thm s14-project-seven-fitted-cache-bits-at-valid-length
 (implies (s14-mode-valid (list busy sending length cached))
  (equal (s14-public-cache-view length (loghead 7 cached)) cached))
 :rule-classes nil)
(defthmd s14-cache-view-is-the-whole-successor-of-a-legal-service-edge
 (b* ((s (list busy sending length cached)) (row (s14-mode-row s word)))
  (implies (and (s14-mode-valid s) (integerp word))
   (equal (s14-public-cache-view (caddr row) (loghead 7 (cadddr row))) (cadddr row))))
 :hints (("Goal" :use ((:instance s14-connected-service-modes-one-clock)
    (:instance s14-mode-checks-preserve (s (list busy sending length cached))
      (row (s14-mode-row (list busy sending length cached) word)))
    (:instance s14-project-seven-fitted-cache-bits-at-valid-length
     (busy (car (s14-mode-row (list busy sending length cached) word)))
     (sending (cadr (s14-mode-row (list busy sending length cached) word)))
     (length (caddr (s14-mode-row (list busy sending length cached) word)))
     (cached (cadddr (s14-mode-row (list busy sending length cached) word)))))
    :in-theory (union-theories '(nth (:e zp) (:e binary-+) (:e nth) car-cons cdr-cons) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
(assert-event (and (equal (s14-public-cache-view 129 0) 128)
                   (equal (s14-public-cache-view 128 0) 0)
                   (equal (s14-public-cache-view 128 127) 127)))
