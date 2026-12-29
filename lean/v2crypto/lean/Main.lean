import Hkdf
import Poly1305
import Poly1305Proofs
import Bip324
import RekeyProofs
import CostBounds
import Common.BoundEmit

open ChaCha20
open V2Transport
open BoundEmit

private def exportedTheorems : List Lean.Name := [
  ``hkdf_prk_size,
  ``hkdf_expand32_size,
  ``poly1305_size,
  ``aeadEncrypt_size,
  ``aead_roundtrip,
  ``aead_tag_tamper_reject,
  ``aead_short_cipher_reject,
  ``fsAead_bip324_rekey_224,
  ``fsAead_stream_roundtrip,
  ``bip324_init_symmetry,
  ``bip324_packet_roundtrip,
  ``hkdf_init_cost_bounds,
  ``hkdf_expand32_cost_bounds,
  ``poly1305WithCost_spec,
  ``computeAeadTagWithCost_spec,
  ``chacha20KeystreamFrom_size,
  ``xorBytesWithSteps_spec,
  ``aeadEncryptWithCost_spec,
  ``aeadDecryptWithCost_spec,
  ``fsChaCha20CryptWithCost_spec,
  ``fsChaCha20_amortized_rekey_bound,
  ``chacha20SpanBlocks_epoch_rekey,
  ``fsAeadEncryptWithCost_spec,
  ``fsAeadDecryptWithCost_spec,
  ``fsAead_stream_amortized_rekey_bound,
  ``bip324InitWithCost_spec,
  ``bip324EncryptWithCost_spec,
  ``bip324DecryptPacketWithCost_spec,
  ``bip324_mainnet_4mb_packet_bounds,
  ``bip324_handshake_init_1msg_bounds,
  ``bip324_handshake_inputs_exists,
  ``bip324_handshake_empty_aad_exists,
  ``handshake_1msg_max_poly1305_blocks_tight,
  ``mainnet_4mb_max_packet_bytes_tight,
  ``mainnet_4mb_max_poly1305_blocks_no_aad_tight,
  ``mainnet_4mb_max_poly1305_blocks_max_garbage_aad_tight,
  ``mainnet_4mb_max_xor_steps_tight,
  ``fs_nonce_epoch_injective,
  ``fsAead_nonce_injective,
  ``fsAead_packet_nonce_ne_rekey_nonce,
  ``fsAead_rekey_at_boundary,
  ``fsChaCha20_len3_keystream_disjoint,
  ``fs_length_payload_rekey_lockstep,
  ``bip324_stream_roundtrip,
  ``bip324_stream_roundtrip_from_init,
  ``bip324_stream_roundtrip_multi_rekey,
  ``bip324_bidirectional_stream_roundtrip,
  ``bip324_wire_stream_roundtrip,
  ``bip324_stream_zero_nonce_reuse,
  ``bip324_decoy_filter_transparency,
  ``bip324_decoy_advances_state_identically,
  ``bip324_decoy_insertion_transparency,
  ``bip324_pure_decoy_stream_empty_genuine,
  ``poly1305Loop_eq_polyEval,
  ``poly1305_eq_polyEval,
  ``poly1305_block_bound,
  ``poly1305Clamp_lt_p,
  ``poly1305Clamp_zero_bits,
  ``poly1305Clamp_testBit_zero,
  ``poly1305P_prime,
  ``poly1305Clamp_coprime_p,
  ``polyEval_single_block_diff,
  ``polyEval_single_block_diff_clamped,
  ``polyEval_single_block_ne_empty,
  ``polyEval_append_valid_block_ne_zero,
  ``bip324_session_state_key_bytes_eq,
  ``bip324_handshake_init_hmac_calls_eq,
  ``bip324_handshake_init_sha256_calls_eq,
  ``bip324_handshake_init_sha256_blocks_eq,
  ``bip324_handshake_recv_buf_bytes_eq,
  ``handshake_1msg_packet_bytes_eq,
  ``handshake_1msg_chacha20_blocks_eq,
  ``handshake_1msg_max_poly1305_blocks_le,
  ``handshake_1msg_empty_aad_poly1305_blocks_eq,
  ``handshake_1msg_xor_steps_eq,
  ``mainnet_4mb_max_packet_bytes_le,
  ``mainnet_4mb_max_chacha20_blocks_le,
  ``mainnet_4mb_max_poly1305_blocks_no_aad_le,
  ``mainnet_4mb_max_poly1305_blocks_max_garbage_aad_le,
  ``mainnet_4mb_max_xor_steps_le
]

private def exportedBounds : List BoundSpec := [
  boundEq1Tight "bip324_session_state_key_bytes"
    bip324_session_state_key_bytes_eq (ByteArray.empty, ByteArray.empty, true, false),
  boundCondEq1Tight "bip324_handshake_init_hmac_calls"
    bip324_handshake_init_hmac_calls_eq bip324_handshake_inputs_exists,
  boundCondEq1Tight "bip324_handshake_init_sha256_calls"
    bip324_handshake_init_sha256_calls_eq bip324_handshake_inputs_exists,
  boundCondEq1Tight "bip324_handshake_init_sha256_blocks"
    bip324_handshake_init_sha256_blocks_eq bip324_handshake_inputs_exists,
  boundExact "bip324_handshake_recv_buf_bytes" bip324_handshake_recv_buf_bytes_eq,
  boundCondEq1Tight "handshake_1msg_packet_bytes"
    handshake_1msg_packet_bytes_eq bip324_handshake_inputs_exists,
  boundCondEq1Tight "handshake_1msg_chacha20_blocks"
    handshake_1msg_chacha20_blocks_eq bip324_handshake_inputs_exists,
  boundCondLe1Tight "handshake_1msg_max_poly1305_blocks"
    handshake_1msg_max_poly1305_blocks_le handshake_1msg_max_poly1305_blocks_tight,
  boundCondEq1Tight "handshake_1msg_empty_aad_poly1305_blocks"
    handshake_1msg_empty_aad_poly1305_blocks_eq bip324_handshake_empty_aad_exists,
  boundCondEq1Tight "handshake_1msg_xor_steps"
    handshake_1msg_xor_steps_eq bip324_handshake_inputs_exists,
  boundCondLe1Tight "mainnet_4mb_max_packet_bytes"
    mainnet_4mb_max_packet_bytes_le mainnet_4mb_max_packet_bytes_tight,
  boundCondLe1 "mainnet_4mb_max_chacha20_blocks" mainnet_4mb_max_chacha20_blocks_le,
  boundCondLe1Tight "mainnet_4mb_max_poly1305_blocks_no_aad"
    mainnet_4mb_max_poly1305_blocks_no_aad_le mainnet_4mb_max_poly1305_blocks_no_aad_tight,
  boundCondLe1Tight "mainnet_4mb_max_poly1305_blocks_max_garbage_aad"
    mainnet_4mb_max_poly1305_blocks_max_garbage_aad_le mainnet_4mb_max_poly1305_blocks_max_garbage_aad_tight,
  boundCondLe1Tight "mainnet_4mb_max_xor_steps"
    mainnet_4mb_max_xor_steps_le mainnet_4mb_max_xor_steps_tight
]

#guard validateSpecs exportedBounds exportedTheorems

def main (args : List String) : IO UInt32 :=
  runCostBoundsMain "v2transportlink" {
    pkg := "lean/v2crypto"
    theorems := exportedTheorems
    constants := [
      ("bip324_rekey_interval", BIP324_REKEY_INTERVAL),
      ("bip324_length_len", BIP324_LENGTH_LEN),
      ("bip324_header_len", BIP324_HEADER_LEN),
      ("poly1305_tag_len", POLY1305_TAG_LEN),
      ("poly1305_block_bytes", POLY1305_BLOCK_BYTES),
      ("chacha20_block_bytes", CHACHA20_BLOCK_BYTES),
      ("chacha20_key_bytes", CHACHA20_KEY_BYTES),
      ("sha256_block_bytes", SHA256_BLOCK_BYTES),
      ("sha256_digest_bytes", SHA256_DIGEST_BYTES),
      ("bip324_session_id_len", BIP324_SESSION_ID_LEN),
      ("bip324_garbage_terminator_len", BIP324_GARBAGE_TERMINATOR_LEN),
      ("bip324_expansion", BIP324_EXPANSION),
      ("bip324_state_key_bytes", BIP324_STATE_KEY_BYTES),
      ("bip324_hkdf_info_count", BIP324_HKDF_INFO_COUNT),
      ("bip324_init_hmac_calls", BIP324_INIT_HMAC_CALLS),
      ("bip324_init_sha256_calls", BIP324_INIT_SHA256_CALLS),
      ("bip324_init_sha256_blocks", BIP324_INIT_SHA256_BLOCKS),
      ("bip324_salt_prefix_len", BIP324_SALT_PREFIX_LEN),
      ("bip324_network_magic_len", BIP324_NETWORK_MAGIC_LEN),
      ("bip324_max_hkdf_info_len", BIP324_MAX_HKDF_INFO_LEN),
      ("bip324_max_packet_contents_len", BIP324_MAX_PACKET_CONTENTS_LEN),
      ("max_protocol_message_length", MAX_PROTOCOL_MESSAGE_LENGTH),
      ("v2_max_garbage_len", V2_MAX_GARBAGE_LEN),
      ("v2_handshake_recv_buf_bytes", V2_HANDSHAKE_RECV_BUF_BYTES),
      ("fschacha20_length_epoch_bytes", FSCHACHA20_LENGTH_EPOCH_BYTES),
      ("fschacha20_length_epoch_blocks", FSCHACHA20_LENGTH_EPOCH_BLOCKS)
    ]
    bounds := exportedBounds
    coreConstChecks := [
      .eq "lean_v2crypto_rekey:bip324_rekey_interval" "packets" "packets" "constants.bip324_rekey_interval" "core.bip324_rekey_interval"
        "Live Core REKEY_INTERVAL == Lean v2crypto bip324_rekey_interval and RekeyProofs/Poly1305Proofs theorems present"
        (requiredTheorems := ["bip324_stream_roundtrip", "bip324_stream_zero_nonce_reuse", "bip324_decoy_insertion_transparency", "poly1305P_prime", "polyEval_single_block_diff_clamped"]),
      .eq "lean_v2crypto_framing:bip324_length_len" "bytes" "bytes" "constants.bip324_length_len" "core.bip324_length_len"
        "Live Core BIP324Cipher::LENGTH_LEN == Lean v2crypto bip324_length_len",
      .eq "lean_v2crypto_framing:bip324_header_len" "bytes" "bytes" "constants.bip324_header_len" "core.bip324_header_len"
        "Live Core BIP324Cipher::HEADER_LEN == Lean v2crypto bip324_header_len",
      .eq "lean_v2crypto_framing:poly1305_tag_len" "bytes" "bytes" "constants.poly1305_tag_len" "core.poly1305_tag_len"
        "Live Core Poly1305::TAGLEN == Lean v2crypto poly1305_tag_len",
      .eq "lean_v2crypto_framing:bip324_expansion_core" "bytes" "bytes" "constants.bip324_expansion" "core.bip324_expansion"
        "Live Core BIP324Cipher::EXPANSION == Lean v2crypto bip324_expansion",
      .sum "lean_v2crypto_framing:bip324_expansion" "bytes" "bytes" "constants.bip324_expansion" ["constants.bip324_length_len", "constants.bip324_header_len", "constants.poly1305_tag_len"]
        "Lean v2crypto bip324_expansion == length(3) + header(1) + tag(16)",
      .sum "lean_v2crypto_packet:mainnet_4mb_max_packet_bytes" "bytes" "bytes" "bounds.mainnet_4mb_max_packet_bytes" ["core.max_protocol_message_length", "core.bip324_expansion"]
        "Lean v2crypto mainnet_4mb_max_packet_bytes == Live Core MAX_PROTOCOL_MESSAGE_LENGTH + Live Core BIP324Cipher::EXPANSION"
    ]
  } args
