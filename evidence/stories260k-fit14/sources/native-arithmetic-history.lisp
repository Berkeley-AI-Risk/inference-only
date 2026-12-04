(in-package "SV")
(include-book "native-arithmetic-issue-inputs" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defun s14-native-arithmetic-history (prior rx-bits)
  (if (endp rx-bits) prior
    (s14-native-arithmetic-history (s14-public-native-high prior 1 (car rx-bits))
                                   (cdr rx-bits))))

(defun s14-native-arithmetic-window-p (pc age prior rx-bits)
  (if (endp rx-bits) t
    (let ((rx (car rx-bits)))
      (and (s14-native-arithmetic-window-p pc (1+ age) (s14-public-native-high prior 1 rx)
                                           (cdr rx-bits))
           (bitp rx)
           (equal (svex-eval (s14-arithmetic-live-at pc age) (s14-public-native-base 1 rx prior)) 1)))))
