; Recover both checked FETCH clocks at their exact endpoints before ISSUE.
(in-package "SV")

(include-book "native-joint-v2-saved-fetch-bank-inputs"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-joint-v2-issue-entry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-fetch-dependent-operands"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "std/lists/append" :dir :system))

(defthmd s14-v2-scratch-clock-evidence-holds-before-an-appended-suffix
  (let* ((rom (acl2::stories260k-fixed-rom))
         (initial (s14-public-native-high (s14-native-cold powerup) 0 1)))
    (implies (s14-scratch-service-history-inputs (append history suffix) 1 rom initial (acl2::tp-reset))
      (s14-scratch-service-history-inputs history 1 rom initial (acl2::tp-reset))))
  :hints (("Goal"
    :use ((:instance s14-scratch-clock-inputs-append-at-the-actual-storage-endpoint
             (bank :x) (edge 1) (rom (acl2::stories260k-fixed-rom))
             (prior (s14-public-native-high (s14-native-cold powerup) 0 1))
             (phase nil) (ref (acl2::tp-reset)) (marks nil) (defined nil)))
    :in-theory (union-theories '((:e natp)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-v2-each-selected-fetch-bank-inherits-its-clock-inputs
   (implies (and (member-equal bank banks)
                 (s14-reached-fetch-bank-clock-input-list-p banks history powerup rx))
     (s14-reached-fetch-bank-clock-inputs-p bank history powerup rx))
   :hints (("Goal" :induct (len banks)
     :in-theory (union-theories '(s14-reached-fetch-bank-clock-input-list-p
          member-equal (:induction len) endp (:e endp) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))))))

(defthmd s14-v2-the-saved-bank-list-includes-the-exception-inputs
  (implies (s14-reached-fetch-bank-clock-input-list-p *s14-fetch-history-banks* history powerup rx)
    (s14-reached-fetch-bank-clock-input-list-p '(:tape :weights :rotary :exp) history powerup rx))
  :hints (("Goal"
    :use ((:instance s14-v2-each-selected-fetch-bank-inherits-its-clock-inputs
             (bank :tape) (banks *s14-fetch-history-banks*))
          (:instance s14-v2-each-selected-fetch-bank-inherits-its-clock-inputs
             (bank :weights) (banks *s14-fetch-history-banks*))
          (:instance s14-v2-each-selected-fetch-bank-inherits-its-clock-inputs
             (bank :rotary) (banks *s14-fetch-history-banks*))
          (:instance s14-v2-each-selected-fetch-bank-inherits-its-clock-inputs
             (bank :exp) (banks *s14-fetch-history-banks*)))
    :expand ((s14-reached-fetch-bank-clock-input-list-p '(:tape :weights :rotary :exp) history powerup rx)
             (s14-reached-fetch-bank-clock-input-list-p '(:weights :rotary :exp) history powerup rx)
             (s14-reached-fetch-bank-clock-input-list-p '(:rotary :exp) history powerup rx)
             (s14-reached-fetch-bank-clock-input-list-p '(:exp) history powerup rx)
             (s14-reached-fetch-bank-clock-input-list-p nil history powerup rx))
    :in-theory (union-theories '((:e member-equal) (:e endp) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-v2-current-legal-control-supplies-the-issue-owner-inputs
  (b* ((rom (acl2::stories260k-fixed-rom)) (prior (car prefix)))
    (implies (s14-v2-prefix-state-p :x probe rom tape prefix)
      (s14-fitted-owner-inputs-known prior 1 rx)))
  :hints (("Goal"
    :use ((:instance s14-typed-native-control-registers-supply-every-owner-input-mask
             (prior (car prefix)) (rst 1)))
    :in-theory (union-theories '(s14-v2-prefix-state-p s14-joined-service-invariant-p
          s14-joint-defined-scratch-p s14-joint-public-and-storage-alignment
          s14-native-legal-control-statep (:e bitp))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-v2-two-saved-fetches-supply-the-numbered-exception-inputs
  (b* ((rom (acl2::stories260k-fixed-rom))
       ((list & & & & ref & & & fetch & &) prefix)
       ((list entry entry-ref & first-edge r0 r1) fetch)
       (history (s14-v2-before-first-fetch prefix))
       (extended (append history (list (list 1 r0))))
       (old (s14-fetch-storage-prefix :x history powerup))
       (new (s14-fetch-storage-prefix :x extended powerup))
       (middle (car new)) (middle-ref (caddr new))
       (initial (s14-public-native-high (s14-native-cold powerup) 0 1)))
    (implies (and (s14-v2-prefix-state-p :x probe rom tape prefix)
                  (equal (acl2::tp-get :age ref) 2)
                  (equal (acl2::m5ds-phase (list 1 rx) ref) :run)
                  (s14-v2-fetch-has-the-literal-entry-prefix-p powerup prefix)
                  (s14-v2-prefix-tested-scratch-clocks-p powerup prefix)
                  (s14-v2-saved-fetch-bank-inputs-p powerup prefix))
      (and (equal entry (car old))
           (equal entry-ref (caddr old))
           (equal first-edge (+ 1 (len history)))
           (equal ref (acl2::m5ds-next (list 1 r1) (+ 2 (len history)) rom middle-ref))
           (s14-checked-fetch-sample-p entry r0 entry-ref)
           (s14-checked-fetch-sample-p middle r1 middle-ref)
           (equal (acl2::m5ds-phase (list 1 r0) entry-ref) :run)
           (equal (acl2::m5ds-phase (list 1 r1) middle-ref) :run)
           (s14-scratch-service-history-inputs history 1 rom initial (acl2::tp-reset))
           (s14-scratch-service-history-inputs extended 1 rom initial (acl2::tp-reset))
           (s14-reached-fetch-bank-clock-input-list-p '(:tape :weights :rotary :exp) history powerup r0)
           (s14-reached-fetch-bank-clock-input-list-p '(:tape :weights :rotary :exp) extended powerup r1))))
  :hints (("Goal"
    :use ((:instance acl2::m5ds-phase-run-has-old-busy
             (acl2::pins (list 1 rx)) (acl2::s (car (cddddr prefix))))
          (:instance s14-fetch-old-prefix-appends-the-literal-physical-and-original-clock
             (bank :x) (history (s14-v2-before-first-fetch prefix))
             (pins (list 1 (car (cddddr (car (cddddr (cddddr prefix))))))))
          (:instance s14-v2-the-saved-bank-list-includes-the-exception-inputs
             (history (s14-v2-before-first-fetch prefix))
             (rx (car (cddddr (car (cddddr (cddddr prefix)))))))
          (:instance s14-v2-the-saved-bank-list-includes-the-exception-inputs
             (history (append (s14-v2-before-first-fetch prefix)
                        (list (list 1 (car (cddddr (car (cddddr (cddddr prefix)))))))))
             (rx (cadr (cddddr (car (cddddr (cddddr prefix)))))))
          (:instance s14-v2-scratch-clock-evidence-holds-before-an-appended-suffix
             (history (s14-v2-before-first-fetch prefix))
             (suffix (list (list 1 (car (cddddr (car (cddddr (cddddr prefix))))))
                           (list 1 (cadr (cddddr (car (cddddr (cddddr prefix)))))))))
          (:instance s14-v2-scratch-clock-evidence-holds-before-an-appended-suffix
             (history (append (s14-v2-before-first-fetch prefix)
                        (list (list 1 (car (cddddr (car (cddddr (cddddr prefix)))))))))
             (suffix (list (list 1 (cadr (cddddr (car (cddddr (cddddr prefix))))))))))
    :in-theory (union-theories '(s14-v2-prefix-state-p s14-actual-two-fetch-path-p
          s14-checked-two-fetch-samples-p s14-v2-fetch-has-the-literal-entry-prefix-p
          s14-v2-prefix-tested-scratch-clocks-p s14-v2-saved-fetch-bank-inputs-p
          acl2::associativity-of-append acl2::append-of-cons acl2::append-when-not-consp
          acl2::fold-consts-in-+
          acl2::associativity-of-+ acl2::commutativity-of-+
          (:e equal) (:e binary-+) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
