(in-package "SV")
(include-book "payload-observer" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

; A sampled reset can be presented with arbitrary old completion state.
; A reset cancels the tape write and the response, even if the old result
; wires carry a word. The observer therefore needs only the observed permit,
; physical enables and serializer output.
(defthmd s14-authenticated-reset-record
 (implies (and (equal (s14-control-sample :rst pre) 0)
               (equal (s14-control-sample :permit pre) 1)
               (equal (s14-control-sample :respond pre) 0)
               (equal (s14-control-sample :uart post) 1)
               (not (s14-active-physical-rows acl2::*s14-native-event-lanes* 0 nil pre post))
               (not (s14-active-physical-rows acl2::*s14-native-event-lanes* 0 t pre post))
               (not (s14-observed-issue-classes pre post))
               (not (s14-check-terminal-aliases *s14-physical-strobe-fields* pre post)))
    (equal (s14-observe-verified-board-edge pre post edge ghost)
           (list '(((:uart-tx . 1)) ((:reset))) nil)))
 :hints (("Goal" :in-theory (e/d (s14-observe-verified-board-edge s14-observe-board-edge)
          (s14-control-sample s14-active-physical-rows s14-observed-issue-classes
           s14-observed-issue-args s14-recover-physical-destination s14-order-physical-reads
           s14-check-terminal-aliases)))))

(defun s14-probes-are (wires value snapshot)
 (if (endp wires) t
   (and (equal (s14-probe-bit (car wires) snapshot) value)
        (s14-probes-are (cdr wires) value snapshot))))

(defthm s14-probes-are-of-append
 (equal (s14-probes-are (append a b) value snapshot)
        (and (s14-probes-are a value snapshot) (s14-probes-are b value snapshot)))
 :hints (("Goal" :induct (len a))))

(defthm s14-all-zero-probes-encode-zero
 (implies (s14-probes-are wires 0 snapshot)
          (equal (s14-probe-word wires snapshot) 0))
 :hints (("Goal" :induct (s14-probes-are wires 0 snapshot)
          :in-theory (disable s14-probe-bit))))

(defun s14-row-enable-probes (lanes)
 (if (endp lanes) nil
  (list* (nth 2 (car lanes)) (nth 3 (car lanes)) (s14-row-enable-probes (cdr lanes)))))

(defthm s14-all-off-lanes-are-absent
 (implies (s14-probes-are (s14-row-enable-probes lanes) 0 pre)
          (equal (s14-active-physical-rows lanes n writep pre post) nil))
 :hints (("Goal" :induct (s14-active-physical-rows lanes n writep pre post)
          :in-theory (disable s14-probe-bit s14-lane-address s14-lane-word))))

(defthm s14-sampled-word-of-single-known-contact
 (implies (bitp (s14-probe-bit wire snapshot))
          (equal (s14-probe-word (list wire) snapshot) (s14-probe-bit wire snapshot)))
 :hints (("Goal" :in-theory (disable s14-probe-bit))))

(defun s14-strobe-probes-in-order (fields)
 (if (endp fields) nil
  (let* ((name (caar fields))
         (logic (assoc-equal name acl2::*s14-physical-issue-pins*))
         (pin (assoc-equal (concatenate 'string "formal/" name) acl2::*s14-physical-issue-pins*)))
    (append (cadr logic) (cadr pin) (s14-strobe-probes-in-order (cdr fields))))))

(defun s14-pre-edge-strobe-probes-present (fields)
 (if (endp fields) t
  (let ((name (caar fields)))
    (and (equal (cadar fields) :pre)
         (assoc-equal name acl2::*s14-physical-issue-pins*)
         (assoc-equal (concatenate 'string "formal/" name) acl2::*s14-physical-issue-pins*)
         (s14-pre-edge-strobe-probes-present (cdr fields))))))

(defthmd s14-no-terminal-alias-errors-when-all-pre-strobes-off
 (implies (and (s14-pre-edge-strobe-probes-present fields)
               (s14-probes-are (s14-strobe-probes-in-order fields) 0 pre))
          (equal (s14-check-terminal-aliases fields pre post) nil))
 :hints (("Goal" :induct (s14-check-terminal-aliases fields pre post)
          :in-theory (union-theories '(s14-strobe-probes-in-order s14-pre-edge-strobe-probes-present
               s14-check-terminal-aliases s14-issued-connected-word s14-issued-pin-word
               s14-probes-are-of-append s14-all-zero-probes-encode-zero endp car-cons cdr-cons
               (:e binary-append) (:e equal) (:e not)) (theory 'minimal-theory)))))
