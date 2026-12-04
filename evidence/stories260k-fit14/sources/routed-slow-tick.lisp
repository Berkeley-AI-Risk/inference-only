(in-package "SV")
(include-book "observer-controls" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "divider-edge" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "routed-slow-inputs" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defun s14-slow-routed-post-forms (gates cuts outputs groups)
  (let* ((env (s14-native-compile gates (s14-model-native-cuts cuts nil)))
         (terms (s14-observer-pack (s14-native-lookup outputs env) groups)))
    (prog2$ (fast-alist-free env) terms)))

(defconst *s14-routed-root-next*
  (s14-slow-routed-post-forms acl2::*s14-iterative-root-gates* acl2::*s14-iterative-root-cuts*
                             acl2::*s14-iterative-root-outputs* acl2::*s14-iterative-root-groups*))
(defconst *s14-routed-divider-next*
  (s14-slow-routed-post-forms acl2::*s14-iterative-divider-gates* acl2::*s14-iterative-divider-cuts*
                             acl2::*s14-iterative-divider-outputs* acl2::*s14-iterative-divider-groups*))

(defun s14-routed-slow-ticking-env (pc age iter shift remainder work value other)
  (pairlis$ '("pc" "age" "iter" "shift" "remainder" "work" "value" "other"
              "busy" "fault" "rst" "permit" "engine_busy" "valid")
            (list pc age iter shift remainder work value other 1 0 1 1 1 0)))

(defun s14-routed-root-tick (pc age iter shift remainder work value other)
  (let ((env (s14-routed-slow-ticking-env pc age iter shift remainder work value other)))
    (with-fast-alist env (svexlist-eval *s14-routed-root-next* env))))

(defun s14-routed-divider-tick (pc age iter shift remainder work value divisor negative zero fault other)
  (let ((env (list* (cons "divisor" divisor) (cons "negative" negative)
                    (cons "zero" zero) (cons "engine_fault" fault)
                    (s14-routed-slow-ticking-env pc age iter shift remainder work value other))))
    (with-fast-alist env (svexlist-eval *s14-routed-divider-next* env))))

(fgl::def-fgl-thm s14-fitted-root-tick-and-response-are-the-reference-digit-step
  (implies
   (and (unsigned-byte-p 8 pc) (unsigned-byte-p 7 age) (unsigned-byte-p 5 iter)
        (unsigned-byte-p 46 shift) (unsigned-byte-p 45 remainder) (unsigned-byte-p 23 work)
        (unsigned-byte-p 23 value) (unsigned-byte-p acl2::*s14-iterative-root-other* other))
   (b* ((actual (s14-routed-root-tick pc age iter shift remainder work value other))
        ((list & next-busy next-iter next-shift next-rem next-root next-valid next-result &)
         (s14-root-edge-model (list 1 iter shift remainder work 0 value 0) 1 0 0 0 0)))
     (equal actual (list next-busy next-valid next-iter next-shift (loghead 45 next-rem) next-root next-result))))
  :rule-classes nil)

(fgl::def-fgl-thm s14-fitted-divider-tick-and-response-are-the-reference-digit-step
  (implies
   (and (unsigned-byte-p 8 pc) (unsigned-byte-p 7 age) (unsigned-byte-p 6 iter)
        (unsigned-byte-p 64 shift) (unsigned-byte-p 64 remainder) (unsigned-byte-p 63 work)
        (unsigned-byte-p 64 value) (unsigned-byte-p 64 divisor)
        (bitp negative) (bitp zero) (bitp fault) (unsigned-byte-p acl2::*s14-iterative-divider-other* other))
   (b* ((actual (s14-routed-divider-tick pc age iter shift remainder work value divisor negative zero fault other))
        ((list & next-busy next-iter next-negative next-zero next-divisor next-shift next-work next-rem
               next-valid next-result next-fault)
         (s14-div-edge-model (list 1 iter negative zero divisor shift work remainder 0 value fault) 1 0 0 0 0 0)))
     (equal actual (list next-busy next-valid next-iter next-shift (loghead 64 next-rem)
                         (loghead 63 next-work) next-result next-divisor next-negative next-zero next-fault))))
  :rule-classes nil)
