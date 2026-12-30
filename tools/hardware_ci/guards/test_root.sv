`timescale 1ns/1ps
// Exercise the combined design's model admission, including both signatures.
module test_root;
    bit clk, reset_n, present, last, altered;
    bit [7:0] octet;
    wire ready, accepted, failed;
    wire [255:0] commitment, image;
    localparam int BYTES = 115396;
    bit [7:0] frame [0:BYTES-1];
    logic [255:0] wanted;

    swic_boot_admission #(.SHARE_VERIFIER(1'b1), .SHARE_LMS_HASH(1'b1)) dut (
        .clk(clk), .reset_n(reset_n), .boot_valid_i(present), .boot_ready_o(ready),
        .boot_byte_i(octet), .boot_last_i(last), .sealed_o(accepted), .fail_closed_o(failed),
        .expected_image_sha_o(image), .model_commitment_o(commitment),
        .digest_read_i(1'b0), .digest_address_i('0), .digest_data_o(),
        .metadata_read_i(1'b0), .metadata_address_i('0), .metadata_data_o(),
        .lease_crypto_reset_n_i(1'b0), .lease_crypto_start_i(1'b0),
        .lease_key_id_i('0), .lease_key_root_i('0),
        .lease_signature_byte_i('0), .lease_message_byte_i('0), .lease_signature_ready_i(1'b0),
        .lease_signature_address_o(), .lease_message_address_o(), .lease_crypto_busy_o(),
        .lease_crypto_done_o(), .lease_crypto_valid_o(), .lease_crypto_fault_o(),
        .nonce_hash_start_i(1'b0), .nonce_hash_byte_valid_i(1'b0), .nonce_hash_byte_i('0),
        .nonce_hash_available_o(), .nonce_hash_done_o(), .nonce_hash_fault_o(),
        .nonce_hash_offset_o(), .nonce_hash_digest_o()
    );

    always #1 clk = !clk;
    initial begin
        repeat (8000000) @(posedge clk);
        $fatal(1, "Admission timeout");
    end

    initial begin
        altered = $test$plusargs("alter");
        $readmemh("A.hex", frame);
        for (int i = 72; i < 104; i++) wanted = {wanted[247:0], frame[i]};
        repeat (4) @(negedge clk);
        reset_n = 1;
        @(negedge clk);
        for (int i = 0; i < BYTES; i++) begin
            if (!ready || accepted || failed) $fatal(1, "Unexpected frame status");
            present = 1;
            last = (i == BYTES-1);
            // Change the last payload byte. Keep the signed manifest intact.
            octet = frame[i] ^ ((last && altered) ? 8'd1 : 8'd0);
            @(negedge clk);
        end
        present = 0;
        last = 0;
        while (!failed && !accepted) begin
            if (commitment !== 0 || image !== 0) $fatal(1, "Data visible during admission");
            @(negedge clk);
        end
        if (altered) begin
            if (accepted) $fatal(1, "ROOT_ACCEPTED_ALTERED");
            repeat (4) begin
                if (!failed || accepted || commitment !== 0 || image !== 0)
                    $fatal(1, "Model remained visible");
                @(negedge clk);
            end
            $display("PASS root refused changed metadata");
        end else begin
            if (failed || !accepted || commitment !== wanted || image === 0)
                $fatal(1, "Genuine model admission failed");
            $display("PASS root admitted signed model A");
        end
        $finish;
    end
endmodule
