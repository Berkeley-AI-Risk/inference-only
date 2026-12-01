// internal review. The die's long-term link identity: die id, static X25519 key pair, and for each port
// (0 = UP, 1 = DOWN) the pinned peer die id, the pinned peer static public key and the pairwise PSK.
//   EMULATION = 0 (ASIC): read from the one-time-programmable store (link_otp). The static private
//     key is generated on die from the TRNG at manufacture and never leaves; enrollment writes only
//     public values (peer ids and public keys) and the PSK.
//   EMULATION = 1 (FPGA): LABELLED EMULATION. The published test identity of physical POSITION
//     (link_emulation_identity.svh, generated from ref/lka_ref.py). Anyone can read these values;
//     the FPGA build therefore demonstrates the protocol and its traces, not its secrecy.
module link_identity #(parameter bit EMULATION = 1, parameter int CARD_RANKS = 8, parameter int POSITION = 0) (
    output logic [63:0] die_id,
    output logic [255:0] static_sk, static_pk,
    output logic [1:0][63:0] peer_id,
    output logic [1:0][255:0] peer_pk, psk,
    output logic [255:0] entropy_label   // emulation only: the seed label of POSITION (0 in the ASIC)
);
`include "link_emulation_identity.svh"
    if (EMULATION) begin: emulation
        if (CARD_RANKS == 8) begin: c8
            assign die_id = LKA_EMU8_ID[64*POSITION +: 64];
            assign static_sk = LKA_EMU8_SK[256*POSITION +: 256];
            assign static_pk = LKA_EMU8_PK[256*POSITION +: 256];
            assign peer_id = LKA_EMU8_PEER_ID[128*POSITION +: 128];
            assign peer_pk = LKA_EMU8_PEER_PK[512*POSITION +: 512];
            assign psk = LKA_EMU8_PSK[512*POSITION +: 512];
            assign entropy_label = LKA_EMU8_SEED_LABEL[256*POSITION +: 256];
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
