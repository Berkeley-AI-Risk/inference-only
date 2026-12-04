; A live decoded ordinary operand has its mark in the original service
; invariant, independently of the data and current arithmetic result.
(in-package "SV")

(include-book "native-joint-scratch-source-rows" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(local
 (defthmd s14-service-cold-block-requires-ready-sources-at-its-first-instruction
   (let ((dec (acl2::tp-decode block (- (acl2::tp-count block) left))))
     (implies (posp left)
       (equal (acl2::s14-cold-block left block marks)
              (and (acl2::s14-ready-scratch-args (cddar dec) (cadr dec) marks)
                   (acl2::s14-cold-block (1- left) block
                     (acl2::s14-marks-after-instruction dec marks))))))
   :hints (("Goal" :expand ((acl2::s14-cold-block left block marks))
     :in-theory (e/d (acl2::s14-marks-after-instruction)
                   (acl2::s14-cold-block acl2::tp-decode acl2::tp-count acl2::s14-outside-scratch
                    acl2::tp-address acl2::s14-mark-word acl2::s14-ready-scratch-args))))))

(local
 (defthmd s14-service-source-ready-list-marks-each-ordinary-argument
   (implies (and (acl2::s14-ready-scratch-args args env marks) (member-equal arg args)
                 (consp arg) (not (acl2::s14-outside-scratch (car arg))))
     (acl2::s14-word-defined (acl2::tp-address arg env) marks))
   :hints (("Goal" :induct (len args)
     :in-theory (e/d (acl2::s14-ready-scratch-args member-equal)
                   (acl2::s14-outside-scratch acl2::s14-word-defined acl2::tp-address))))))

(local
 (defthmd s14-service-original-cold-cursor-supplies-the-current-source-list
   (let* ((p (acl2::tp-get :plan ref)) (dec (acl2::s14-cold-current-decode ref)))
     (implies (and (consp p) (s14-original-service-cold-state-p ref marks))
       (acl2::s14-ready-scratch-args (cddar dec) (cadr dec) marks)))
   :hints (("Goal"
     :use ((:instance s14-service-cold-block-requires-ready-sources-at-its-first-instruction
             (left (- (acl2::tp-count (car (acl2::tp-get :plan ref)))
                      (nfix (acl2::tp-get :index ref))))
             (block (car (acl2::tp-get :plan ref)))))
     :in-theory (e/d (s14-original-service-cold-state-p acl2::s14-cold-current-cursor-ready
                       acl2::s14-cold-operating-plan acl2::s14-cold-current-decode)
                    (acl2::s14-cold-block acl2::s14-cold-plan acl2::tp-count acl2::tp-decode
                     acl2::m5d-positive-blocks acl2::s14-mark-word acl2::s14-ready-scratch-args
                     acl2::s14-outside-scratch acl2::tp-address))
     :do-not-induct t))))

(defthmd s14-running-original-service-marks-each-current-ordinary-operand
  (let ((dec (acl2::s14-cold-current-decode ref)))
    (implies (and (consp (acl2::tp-get :plan ref)) (s14-original-service-cold-state-p ref marks)
                  (member-equal arg (cddar dec)) (consp arg)
                  (not (acl2::s14-outside-scratch (car arg))))
      (acl2::s14-word-defined (acl2::tp-address arg (cadr dec)) marks)))
  :hints (("Goal"
    :use (s14-service-original-cold-cursor-supplies-the-current-source-list
          (:instance s14-service-source-ready-list-marks-each-ordinary-argument
            (args (cddar (acl2::s14-cold-current-decode ref)))
            (env (cadr (acl2::s14-cold-current-decode ref)))))
    :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)))
