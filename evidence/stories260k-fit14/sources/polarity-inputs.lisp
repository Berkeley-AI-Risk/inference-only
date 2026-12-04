(in-package "ACL2")
(defconst *s14-multiply-polarity-gates* '(
("rotary_sine_7" 256 "pc[5]" "pc[6]" "pc[7]" "pc[4]")
("n12787_1_4" 32767 "rotary_sine_7" "pc[0]" "pc[1]" "pc[2]")
("n12787_8" 32768 "rotary_sine_7" "pc[0]" "pc[1]" "pc[2]")
))
(defconst *s14-multiply-polarity-cuts* '(
("pc[5]" "pc" 5)
("pc[6]" "pc" 6)
("pc[7]" "pc" 7)
("pc[4]" "pc" 4)
("pc[0]" "pc" 0)
("pc[1]" "pc" 1)
("pc[2]" "pc" 2)
))
(defconst *s14-multiply-polarity-outputs* '(
"n12787_1_4"
"n12787_8"
))
(defconst *s14-multiply-polarity-contacts* '(
("select" ("chip/service/core/n13045_1_s/I3" "chip/service/core/n13044_1_s/I3" "chip/service/core/n13043_1_s/I3" "chip/service/core/n13042_1_s/I3" "chip/service/core/n13041_1_s/I3" "chip/service/core/n13040_1_s/I3" "chip/service/core/n13039_1_s/I3" "chip/service/core/n13038_1_s/I3" "chip/service/core/n13037_1_s/I3" "chip/service/core/n13036_1_s/I3" "chip/service/core/n13035_1_s/I3" "chip/service/core/n13034_1_s/I3" "chip/service/core/n13033_1_s/I3" "chip/service/core/n13032_1_s/I3" "chip/service/core/n13031_1_s/I3" "chip/service/core/n13030_1_s/I3" "chip/service/core/n13029_1_s/I3" "chip/service/core/n13028_1_s/I3" "chip/service/core/n13027_1_s/I3" "chip/service/core/n13026_1_s/I3" "chip/service/core/n13025_1_s/I3" "chip/service/core/n13024_1_s/I3" "chip/service/core/n13023_1_s/I3" "chip/service/core/n13022_1_s/I3" "chip/service/core/n13021_1_s/I3" "chip/service/core/n13020_1_s/I3" "chip/service/core/n13019_1_s/I3" "chip/service/core/n13018_1_s/I3" "chip/service/core/n13017_1_s/I3" "chip/service/core/n13016_1_s/I3" "chip/service/core/n13015_1_s/I3" "chip/service/core/n13014_1_s/I3" "chip/service/core/n13013_1_s/I3" "chip/service/core/n13012_1_s/I3" "chip/service/core/n13011_1_s/I3" "chip/service/core/n13010_1_s/I3" "chip/service/core/n13009_1_s/I3" "chip/service/core/n13008_1_s/I3" "chip/service/core/n13007_1_s/I3" "chip/service/core/n13006_1_s/I3" "chip/service/core/n13005_1_s/I3" "chip/service/core/n13004_1_s/I3" "chip/service/core/n13003_1_s/I3" "chip/service/core/n13002_1_s/I3" "chip/service/core/n13001_1_s/I3" "chip/service/core/n13000_1_s/I3" "chip/service/core/n12999_1_s/I3" "chip/service/core/n12998_1_s/I3" "chip/service/core/n12997_1_s/I3" "chip/service/core/n12996_1_s/I3" "chip/service/core/n12995_1_s/I3" "chip/service/core/n12994_1_s/I3" "chip/service/core/n12993_1_s/I3" "chip/service/core/n12992_1_s/I3" "chip/service/core/n12991_1_s/I3" "chip/service/core/n12990_1_s/I3" "chip/service/core/n12989_1_s/I3" "chip/service/core/n12988_1_s/I3" "chip/service/core/n12987_1_s/I3" "chip/service/core/n12986_1_s/I3" "chip/service/core/n12985_1_s/I3" "chip/service/core/n12984_1_s/I3" "chip/service/core/n12983_1_s/I3" "chip/service/core/n12982_1_s/I3"))
("carry" ("chip/service/core/n13045_1_s/CIN"))
("select-net" ("chip/service/core/n12787_1_4"))
("carry-net" ("chip/service/core/n12787_8"))
))
