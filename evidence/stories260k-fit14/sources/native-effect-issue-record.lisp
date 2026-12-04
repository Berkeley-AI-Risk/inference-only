(in-package "SV")
(include-book "native-effect-issue-sites" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(defun s14-issue-recognized-operation-p (class op)
 (case class (:fast (member-eq op '(:copy :embed :lut :add :sub :abs :sat :max :sign-select :winner)))
       (:general (member-eq op '(:mul :mac :msub))) (:trained (eq op :mac)) (:divider (eq op :div)) (:root (eq op :isqrt))))
(defun s14-issue-fitted-code (pc) (car (nth pc *s14-native-observer-roles*)))
(defun s14-issue-compatible-sites (pcs)
 (if (endp pcs) t
    (let ((pc (car pcs)))
     (and (natp pc) (equal (s14-issue-fitted-code pc) (car (nth pc *s14-pc-insns*)))
          (s14-issue-recognized-operation-p (s14-ordinary-approved-engine pc) (s14-issue-fitted-code pc))
          (s14-issue-compatible-sites (cdr pcs))))))
(assert-event (s14-issue-compatible-sites (reverse (s14-native-enable-site-range 104))))
(local (defthmd s14-issue-compatible-member
 (implies (and (s14-issue-compatible-sites pcs) (member-equal pc pcs))
    (and (natp pc) (equal (s14-issue-fitted-code pc) (car (nth pc *s14-pc-insns*)))
         (s14-issue-recognized-operation-p (s14-ordinary-approved-engine pc) (s14-issue-fitted-code pc))))
 :hints (("Goal" :induct (len pcs) :in-theory (union-theories '((:induction len) s14-issue-compatible-sites member-equal endp)
             (theory 'minimal-theory))))))
(defthmd s14-issue-all-fitted-registered-operation-decodes-agree-with-the-original-104-instructions
 (implies (member-equal pc (reverse (s14-native-enable-site-range 104)))
    (and (natp pc) (equal (s14-issue-fitted-code pc) (car (nth pc *s14-pc-insns*)))
         (s14-issue-recognized-operation-p (s14-ordinary-approved-engine pc) (s14-issue-fitted-code pc))))
 :hints (("Goal" :use ((:instance s14-issue-compatible-member (pcs (reverse (s14-native-enable-site-range 104)))))
   :in-theory (union-theories '((:e s14-issue-compatible-sites) (:e reverse) (:e s14-native-enable-site-range))
           (theory 'minimal-theory)) :do-not-induct t)))
(defund s14-issue-previous-fetch-arguments (pc pre ghost)
 (s14-observed-issue-args (cadr (nth pc *s14-native-observer-roles*)) (cadr ghost) (s14-control-sample :i pre) pre))
(defund s14-issue-destination-address-from-the-port (pc pre)
 (s14-recover-physical-destination pc (if (member-eq (s14-issue-fitted-code pc) '(:div :isqrt)) 127 7)
      (s14-control-sample :i pre) (s14-control-sample :j pre) (s14-control-sample :k pre)
      (s14-control-sample :ell pre) (s14-control-sample :pos pre) pre))
(defun s14-issue-consumed-code (class op pre)
 (if (member-eq class '(:trained :general)) (s14-consumed-combine-op op pre) op))
(defund s14-issue-clocked-consumer-word-event (class op args dst owner pre post)
 (list :issue owner (s14-issue-consumed-code class op pre) (s14-native-issued-arguments class op args pre post) dst))
(defund s14-issue-all-physical-operand-checks (class op args pre post)
 (append (s14-native-issue-differences class op args pre post)
         (s14-issued-field :fetched-and-consumed args (s14-native-issued-arguments class op args pre post))))
(defund s14-issue-original-board-output (class op args dst owner pre post)
 (let ((bad (s14-issue-all-physical-operand-checks class op args pre post)))
  (cons (s14-issue-clocked-consumer-word-event class op args dst owner pre post)
        (and bad (list (list :physical-issue-payload-mismatch owner class bad))))))
(local (defthmd s14-issue-mapped-class-delivers-one-operation
 (implies (s14-issue-recognized-operation-p class op)
   (equal (s14-probe-issue-events (list class) owner op args dst) (list (list :issue owner op args dst))))
 :hints (("Goal" :in-theory (union-theories '(s14-issue-recognized-operation-p s14-probe-issue-events endp (:e endp) car-cons cdr-cons)
           (theory 'minimal-theory)) :do-not-induct t))))
(local (defthmd s14-issue-placement-is-checked-by-the-actual-primitive-formals
 (equal (s14-authenticate-native-issues (list (list :issue owner op args dst)) (list class) pre post)
        (s14-issue-original-board-output class op args dst owner pre post))
 :hints (("Goal" :in-theory (union-theories '(s14-authenticate-native-issues s14-issue-original-board-output
      s14-issue-all-physical-operand-checks s14-issue-clocked-consumer-word-event s14-issue-consumed-code
      binary-append nth endp (:e endp) (:e zp) (:e binary-+) car-cons cdr-cons)
           (theory 'minimal-theory)) :do-not-induct t))))
(local (defthmd s14-issue-appending-empty-to-its-physical-payload
 (equal (append (s14-issue-original-board-output class op args dst owner pre post) nil)
        (s14-issue-original-board-output class op args dst owner pre post))
 :hints (("Goal" :in-theory (union-theories '(s14-issue-original-board-output binary-append endp
            (:e endp) car-cons cdr-cons) (theory 'minimal-theory)) :do-not-induct t))))
(local (defthmd s14-issue-no-enabled-port-emits-no-event
 (equal (s14-lane-events kind owner nil) nil) :hints (("Goal" :in-theory (enable s14-lane-events)))))
(defthmd s14-issue-clock-captures-exactly-one-engine-event-and-diagnoses-each-physical-payload-mismatch
 (b* ((class (s14-ordinary-approved-engine pc)) (op (s14-issue-fitted-code pc))
      (args (s14-issue-previous-fetch-arguments pc pre ghost)) (dst (s14-issue-destination-address-from-the-port pc pre))
      ((mv rec gh) (s14-physical-record pre post edge ghost)))
  (implies (and (member-equal pc (reverse (s14-native-enable-site-range 104))) (equal (s14-control-sample :pc pre) pc)
       (equal (s14-control-sample :age pre) 2) (equal (s14-control-sample :rst pre) 1)
       (equal (s14-control-sample :permit pre) 1) (equal (s14-control-sample :done pre) 0)
       (equal (s14-control-sample :busy pre) 1) (equal (s14-sampled-storage-strobes acl2::*s14-native-event-lanes* pre) 0)
       (equal (s14-observed-issue-classes pre post) (list class)) (not (s14-check-terminal-aliases *s14-physical-strobe-fields* pre post)))
    (and (equal (cadr rec) (s14-issue-original-board-output class op args dst (car ghost) pre post))
         (equal gh (list (car ghost) (append (cadr ghost) nil))))))
 :hints (("Goal" :use (s14-issue-all-fitted-registered-operation-decodes-agree-with-the-original-104-instructions
        s14-effect-quiescent-storage-or-append-contains-only-the-clocked-tape-write)
   :in-theory (union-theories '(s14-physical-record s14-observe-verified-board-edge s14-observe-board-edge
      s14-issue-fitted-code s14-issue-previous-fetch-arguments s14-issue-destination-address-from-the-port
      s14-issue-mapped-class-delivers-one-operation s14-issue-placement-is-checked-by-the-actual-primitive-formals
      s14-issue-appending-empty-to-its-physical-payload s14-ordering-empty-physical-fetch-set s14-issue-no-enabled-port-emits-no-event
      (:e s14-only-bank) (:e s14-except-bank) (:e s14-address-history) (:e ash) binary-append endp (:e endp)
      mv-nth (:e mv-nth) (:e zp) (:e binary-+) car-cons cdr-cons)
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
