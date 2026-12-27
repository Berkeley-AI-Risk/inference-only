// Simulation only. Uses the published emulation identities in link_emulation_identity.svh.
// TEST ONLY copy (card bench): the emulation position is read at run time (+LINKPOS=n), so that one compiled die model
// serves all eight slots; +LINKSK=n takes only the static key pair from another position (wrong-neighbor test b).
module link_identity #(parameter bit EMULATION = 1, parameter int CARD_RANKS = 8, parameter int POSITION = 0) (
    output logic [63:0] die_id,
    output logic [255:0] static_sk, static_pk,
    output logic [1:0][63:0] peer_id,
    output logic [1:0][255:0] peer_pk, psk,
    output logic [255:0] entropy_label   // emulation only: the seed label of POSITION (0 in the ASIC)
);
`include "link_emulation_identity.svh"
    int pos, skp;
    initial begin
        pos = POSITION; if ($value$plusargs("LINKPOS=%d", pos)) $display("LINKPOS %0d", pos);
        if (pos < 0 || pos > 7) $fatal(1, "LINKPOS");
        skp = pos; if ($value$plusargs("LINKSK=%d", skp)) $display("LINKSK %0d", skp);
    end
    if (EMULATION) begin: emulation
        if (CARD_RANKS == 8) begin: c8
            assign die_id = LKA_EMU8_ID[64*pos +: 64];
            assign static_sk = LKA_EMU8_SK[256*skp +: 256];
            assign static_pk = LKA_EMU8_PK[256*skp +: 256];
            assign peer_id = LKA_EMU8_PEER_ID[128*pos +: 128];
            assign peer_pk = LKA_EMU8_PEER_PK[512*pos +: 512];
            assign psk = LKA_EMU8_PSK[512*pos +: 512];
            assign entropy_label = LKA_EMU8_SEED_LABEL[256*pos +: 256];
        end else if (CARD_RANKS == 16) begin: c16
            assign die_id = LKA_EMU16_ID[64*POSITION +: 64];
            assign static_sk = LKA_EMU16_SK[256*POSITION +: 256];
            assign static_pk = LKA_EMU16_PK[256*POSITION +: 256];
            assign peer_id = LKA_EMU16_PEER_ID[128*POSITION +: 128];
            assign peer_pk = LKA_EMU16_PEER_PK[512*POSITION +: 512];
            assign psk = LKA_EMU16_PSK[512*POSITION +: 512];
            assign entropy_label = LKA_EMU16_SEED_LABEL[256*POSITION +: 256];
        end else begin: unsupported
            initial $fatal(1, "no emulation identity table for this card shape");
        end
    end else begin: otp
        link_otp store(.die_id, .static_sk, .static_pk, .peer_id, .peer_pk, .psk);
        assign entropy_label = '0;
    end
endmodule

// Placeholder for the ASIC OTP macro and its read sequencer (antifuse array, read after reset,
// locked against further programming at enrollment). Outputs zero here, so an ASIC-mode build that
// forgets the macro cannot link: X25519 with a zero pinned key gives a zero DH result and faults.
module link_otp (
    output logic [63:0] die_id,
    output logic [255:0] static_sk, static_pk,
    output logic [1:0][63:0] peer_id,
    output logic [1:0][255:0] peer_pk, psk
);
    assign {die_id, static_sk, static_pk, peer_id, peer_pk, psk} = '0;
endmodule
