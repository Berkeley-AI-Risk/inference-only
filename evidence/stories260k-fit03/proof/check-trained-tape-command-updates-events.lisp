(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-tape-the-independent-decoder-selects-each-fitted-tape-write
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((env (ts-row-edge-env rst rx prior)) (receiver (s14-fitted-receiver-view prior))
        (regs (ts-packet-model-state nil env))
        (reply (ts-link-packet-reply (ts-packet-control-row rst rx env) (nth 6 (s14-rx-decode receiver)) regs)))
 (implies (and (bitp rst) (s14-rxp receiver) (ts-parser-registers-defined-p nil env)
                (ts-parser-interface-defined-p env))
    (equal (svex-eval (ts-lpos-tape-write-contact) env)
           (if (and (equal (car reply) 1) (member-equal (cadr reply) '(#x80 #x81))) 1 0)))))
  (equal (getpropc 'ts-tape-the-independent-decoder-supplies-the-fitted-append-word
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((env (ts-row-edge-env rst rx prior)) (receiver (s14-fitted-receiver-view prior))
        (regs (ts-packet-model-state nil env))
        (reply (ts-link-packet-reply (ts-packet-control-row rst rx env) (nth 6 (s14-rx-decode receiver)) regs)))
 (implies (and (bitp rst) (s14-rxp receiver) (ts-parser-registers-defined-p nil env)
                (ts-parser-interface-defined-p env) (equal reply '(1 #x80)))
   (equal (svex-eval (ts-cdf-tape-payload) env)
          (svex-eval (ts-tape-decoded-append-payload) env)))))
  (equal (getpropc 'ts-tape-the-empty-tape-needs-no-fitted-memory-initialization
                   'acl2::untranslated-theorem nil (w state))
         '(ts-lpos-tape-snapshot-p 0 -1 prior nil))
  (equal (getpropc 'ts-tape-no-fitted-write-retains-the-snapshot
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-lpos-tape-snapshot-p 0 (1- (len tape)) prior tape)
               (ts-qn-bits-p pin)
               (equal (svex-eval (ts-lpos-tape-write-contact) (ts-qn-env pin prior)) 0))
   (ts-lpos-tape-snapshot-p 0 (1- (len tape)) (ts-row-state-after prior pin) tape)))
  (equal (getpropc 'ts-tape-a-fitted-write-appends-the-observed-word-to-the-snapshot
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((env (ts-qn-env pin prior)) (word (svex-eval (ts-cdf-tape-payload) env)) (slot (len tape)))
 (implies (and (ts-lpos-tape-snapshot-p 0 (1- slot) prior tape) (ts-qn-bits-p pin)
               (unsigned-byte-p 8 slot) (unsigned-byte-p 9 word)
               (equal (svex-eval (ts-launch-word 8 "length" nil) env) slot)
               (equal (svex-eval (ts-lpos-tape-write-contact) env) 1))
   (ts-lpos-tape-snapshot-p 0 slot (ts-row-state-after prior pin) (append tape (list word))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-tape-command-updates-events-match)
