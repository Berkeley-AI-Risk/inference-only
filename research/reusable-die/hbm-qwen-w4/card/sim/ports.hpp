// A reference to one die's memory pins on the four-die RTL top.
struct Pins {
    using Top=Vq533_card;
    decltype((std::declval<Top&>().h_live[0])) h_live;
    decltype((std::declval<Top&>().h_req_valid[0])) h_req_valid;
    decltype((std::declval<Top&>().h_req_tag[0])) h_req_tag;
    decltype((std::declval<Top&>().h_req_local[0])) h_req_local;
    decltype((std::declval<Top&>().h_req_addr[0])) h_req_addr;
    decltype((std::declval<Top&>().h_req_ready[0])) h_req_ready;
    decltype((std::declval<Top&>().h_rsp_valid[0])) h_rsp_valid;
    decltype((std::declval<Top&>().h_rsp_tag[0])) h_rsp_tag;
    decltype((std::declval<Top&>().h_rsp_err[0])) h_rsp_err;
    decltype((std::declval<Top&>().h_rsp_addr[0])) h_rsp_addr;
    decltype((std::declval<Top&>().h_rsp_data[0])) h_rsp_data;
    decltype((std::declval<Top&>().h_kv_valid[0])) h_kv_valid;
    decltype((std::declval<Top&>().h_kv_write[0])) h_kv_write;
    decltype((std::declval<Top&>().h_kv_addr[0])) h_kv_addr;
    decltype((std::declval<Top&>().h_kv_wdata[0])) h_kv_wdata;
    decltype((std::declval<Top&>().h_kv_ready[0])) h_kv_ready;
    decltype((std::declval<Top&>().h_kv_rsp_valid[0])) h_kv_rsp_valid;
    decltype((std::declval<Top&>().h_kv_rsp_write[0])) h_kv_rsp_write;
    decltype((std::declval<Top&>().h_kv_rsp_err[0])) h_kv_rsp_err;
    decltype((std::declval<Top&>().h_kv_rsp_addr[0])) h_kv_rsp_addr;
    decltype((std::declval<Top&>().h_kv_rdata[0])) h_kv_rdata;
    decltype((std::declval<Top&>().h_kv_rsp_ready[0])) h_kv_rsp_ready;
    Pins(Top& t,int i):
        h_live(t.h_live[i]),
        h_req_valid(t.h_req_valid[i]),
        h_req_tag(t.h_req_tag[i]),
        h_req_local(t.h_req_local[i]),
        h_req_addr(t.h_req_addr[i]),
        h_req_ready(t.h_req_ready[i]),
        h_rsp_valid(t.h_rsp_valid[i]),
        h_rsp_tag(t.h_rsp_tag[i]),
        h_rsp_err(t.h_rsp_err[i]),
        h_rsp_addr(t.h_rsp_addr[i]),
        h_rsp_data(t.h_rsp_data[i]),
        h_kv_valid(t.h_kv_valid[i]),
        h_kv_write(t.h_kv_write[i]),
        h_kv_addr(t.h_kv_addr[i]),
        h_kv_wdata(t.h_kv_wdata[i]),
        h_kv_ready(t.h_kv_ready[i]),
        h_kv_rsp_valid(t.h_kv_rsp_valid[i]),
        h_kv_rsp_write(t.h_kv_rsp_write[i]),
        h_kv_rsp_err(t.h_kv_rsp_err[i]),
        h_kv_rsp_addr(t.h_kv_rsp_addr[i]),
        h_kv_rdata(t.h_kv_rdata[i]),
        h_kv_rsp_ready(t.h_kv_rsp_ready[i]) {}
};
