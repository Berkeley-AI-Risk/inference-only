"""Elaborate the protected top and check the ROM selected at every instance."""
import os
from pathlib import Path

import pyslang as p


from check_release import HERE, pins


def check(path):
    pins()
    os.chdir(path)
    d = p.driver.Driver()
    d.addStandardArgs()
    cmd = 'slang --top q533_card -I. -DSYNTHESIS ' + ' '.join(Path('sources.f').read_text().split())
    if not (d.parseCommandLine(cmd) and d.processOptions() and d.parseAllSources()):
        raise ValueError('parse')
    c = d.createCompilation()
    top, = c.getRoot().topInstances
    if top.name != 'q533_card' or any(i.isError() for i in c.getAllDiagnostics()):
        raise ValueError('elaboration')
    # No credential, test override or external epoch is a host port.
    ports = {port.name for port in top.body.portList}
    expected_ports = set('''clk por_n clear revoke grant_valid grant_data grant_ready
        cmd_valid cmd cmd_token cmd_ready out_valid out_token out_ready fault h_live
        h_req_valid h_req_tag h_req_local h_req_addr h_req_ready h_rsp_valid h_rsp_tag
        h_rsp_err h_rsp_addr h_rsp_data h_kv_valid h_kv_write h_kv_addr h_kv_wdata
        h_kv_ready h_kv_rsp_valid h_kv_rsp_write h_kv_rsp_err h_kv_rsp_addr
        h_kv_rdata h_kv_rsp_ready'''.split())
    if ports != expected_ports:
        raise ValueError(ports ^ expected_ports)
    for name, module in [('vault','w4_secure_store'),('ladder','w4_keys'),
                         ('collective','w4_agree'),('service.authority','q533_admission')]:
        obj = top.body.lookupName(name)
        if obj is None or obj.definition.name != module or obj.body.isUninstantiated:
            raise ValueError(name)
    for r in range(4):
        base = f'dies[{r}].u.'
        def require(instance, module):
            i = top.body.lookupName(base + instance)
            if i is None or i.definition.name != module or i.body.isUninstantiated:
                raise ValueError((base, instance, module))
        require('peer.route', 'w4_route_keys')
        require('peer.monitor', 'w4_peer_hash')
        for j in range(4):
            for kind in ['tx', 'rx']:
                require(f'peer.stripe[{j}].{kind}', 'w4_record')
        for h in range(2):
            require(f'history.protect{h}', 'w4_history_guard')
            require(f'history.protect{h}.hash', 'w4_history_hash')
            for j in range(27):
                require(f'history.pipes[{j}].head[{h}].engine', 'w4_record')
        for port in ('kv_wdata','kv_rdata','h_kv_wdata','h_kv_rdata'):
            if top.body.lookupName(base+port).type.bitWidth!=5120:
                raise ValueError('pair width '+port)
        for lane in range(129):
            if lane == 128:
                instance, bank = 'embedding_fetch.', f'e{r}.hex'
            else:
                instance, bank = f'projector.lane[{lane}].u.gcm.', f'w{r}_{lane}.hex'
            lookup = top.body.lookupName
            expected = lookup(base + instance + 'ROOT_FILE')
            verifier = lookup(base + instance + 'verify_image')
            if lookup(base+instance+'verify_addr').type.bitWidth!=(11 if lane==128 else 12):
                raise ValueError('digest address')
            if lane<128:
                loc=base+f'projector.lane[{lane}].u.'
                for key,size in [('erase_idx',12),('ring',4096*512),('gcm.rx.tags',18*512),
                                 ('gcm.verify_image.check_addr',12)]:
                    if lookup(loc+key).type.bitstreamWidth!=size:
                        raise ValueError((loc,key,size))
            if (expected.value.value != bank or verifier.definition.name != 'w4_digest'
                    or verifier.body.isUninstantiated):
                raise ValueError((base, instance, bank))
    print('PASS fixed ports, sealed-store boundary, key ladder, package comparator, 4 monitors, 32 peer record engines')
    print('PASS RTL elaboration with SYNTHESIS defined, 8 history guards, 216 record engines, 512 projection banks and 4 embedding banks')


if __name__ == '__main__':
    check(HERE/'rtl')
