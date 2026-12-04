; State the common age-two boundary in terms of the original and fitted histories.
(in-package "SV")

(include-book "native-intake-transaction-prefix" :dir :fit14-writeback
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil
              :ttags :all :load-compiled-file nil)

(defund s14-issue-ordered-fetch-intake-p (entry rx0 rx1 rx pc i j k ell pos limit ghost rom ref)
  (let ((ram (acl2::tp-get :ram ref)) (tape (acl2::tp-get :tape ref)))
    (and (s14-intake-transaction-prefix-p entry rx0 rx1 rx pc i j k ell pos limit ram rom tape)
         (equal (cadr ghost) (s14-intake-history-addresses pc entry rx0 rx1))
         (equal (acl2::tp-get :txn ref)
                (acl2::tp-transaction (list (nth pc *s14-pc-insns*) (s14-entry-locals i j k ell pos))
                                     ram rom tape)))))

