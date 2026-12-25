# acvp_mlkem_extract.py: turn the NIST ACVP-Server ML-KEM internalProjection.json files (keyGen and
# encapDecap, FIPS 203) into one text file of the ML-KEM-1024 cases for tb_mlkem_kat.cpp. Treats the files as data.
#   python3 -I acvp_mlkem_extract.py DIR_WITH_THE_TWO_JSON_FILES > mlkem1024-acvp.txt
# Lines (hex fields as in the JSON):  KG tcId d z ek dk | EN tcId ek dk m c k | DE tcId passed ek dk c k |
#                                     EK tcId passed ek | DK tcId passed ek dk
import json, os, sys
src = sys.argv[1]
for fn in ['ML-KEM-keyGen-FIPS203-internalProjection.json', 'ML-KEM-encapDecap-FIPS203-internalProjection.json']:
    j = json.load(open(os.path.join(src, fn)))
    for g in j['testGroups']:
        if g['parameterSet'] != 'ML-KEM-1024':
            continue
        f = g.get('function', 'keyGen')
        for t in g['tests']:
            if f == 'keyGen': line = ['KG', t['tcId'], t['d'], t['z'], t['ek'], t['dk']]
            elif f == 'encapsulation': line = ['EN', t['tcId'], t['ek'], t['dk'], t['m'], t['c'], t['k']]
            elif f == 'decapsulation': line = ['DE', t['tcId'], int(t['testPassed']), t['ek'], t['dk'], t['c'], t['k']]
            elif f == 'encapsulationKeyCheck': line = ['EK', t['tcId'], int(t['testPassed']), t['ek']]
            elif f == 'decapsulationKeyCheck': line = ['DK', t['tcId'], int(t['testPassed']), t['ek'], t['dk']]
            else: continue
            print(' '.join(str(x) for x in line))
