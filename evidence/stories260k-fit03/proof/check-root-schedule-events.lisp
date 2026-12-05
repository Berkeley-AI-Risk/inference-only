(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-rc-all-three-root-sites-follow-the-exact-clock-schedule
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-rc-site-p pc ell pos limit) (unsigned-byte-p 7 age))
          (ts-rc-model-step pc age ell pos limit)))
  (equal (getpropc 'ts-rc-one-root-entry-determines-the-entire-clock-history
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (natp age) (natp stop) (<= stop 128) (equal (+ age (len pins)) stop)
       (ts-rc-site-p pc ell pos limit) (ts-clearing-clock-pins-p pins prior)
       (ts-rc-aligned-p pc age ell pos limit (car (append pins future)) prior))
    (and (ts-rc-pin-history-p age pins prior)
         (ts-rc-aligned-p pc stop ell pos limit (car future) (ts-row-replay pins prior)))))
  (equal (getpropc 'ts-rc-a-single-program-entry-establishes-all-square-root-controls
                   'acl2::untranslated-theorem nil (w state))
         '(let ((pins (ts-rad-window-pins read hold issue digits terminal held store)))
 (implies (and (ts-rc-site-p pc ell pos limit) (equal (len digits) 22) (equal (len held) 101)
        (ts-clearing-clock-pins-p pins prior) (ts-rc-aligned-p pc 0 ell pos limit read prior))
   (and (ts-rad-window-p read hold issue digits terminal held store prior)
        (ts-rc-aligned-p pc 128 ell pos limit next (ts-row-replay pins prior))))))
  (equal (getpropc 'ts-rc-a-reached-root-instruction-writes-the-reference-square-root
                   'acl2::untranslated-theorem nil (w state))
         '(let ((rad (ts-rad-value read prior)) (pins (ts-rad-window-pins read hold issue digits terminal held store)))
 (implies (and (ts-rc-site-p pc ell pos limit) (equal (len digits) 22) (equal (len held) 101)
    (ts-clearing-clock-pins-p pins prior) (ts-rc-aligned-p pc 0 ell pos limit read prior)
    (unsigned-byte-p 45 rad) (equal (loghead 1 rad) 1))
  (equal (ts-rad-value next (ts-row-replay pins prior)) (acl2::tp-value :isqrt (list (list :immediate rad)))))))
  (equal (getpropc 'ts-rc-a-reached-normalizer-produces-its-positive-model-denominator
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((pins (ts-rad-window-pins read hold issue digits terminal held store))
        (rad (acl2::s14-m1-op :mac 10737 (acl2::s14-rms-scan xs 0) 256))
        (word (ts-rad-value next (ts-row-replay pins prior))))
 (implies (and (ts-rc-site-p pc ell pos limit) (equal (len digits) 22) (equal (len held) 101)
    (ts-clearing-clock-pins-p pins prior) (ts-rc-aligned-p pc 0 ell pos limit read prior)
    (acl2::s14-a16-listp xs) (<= (len xs) 64) (equal (ts-rad-value read prior) rad))
  (and (equal word (acl2::s14-m1-op :isqrt rad 0 0)) (posp word) (unsigned-byte-p 23 word)))))))

(in-package "ACL2")
(value-triple :sampled-fitted-root-schedule-events-match)
