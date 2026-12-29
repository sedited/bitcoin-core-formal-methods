import HttpSpec
import CostBounds
import Common.BoundEmit

open HttpSpec
open BoundEmit

private def exportedTheorems : List Lean.Name := [
  ``disconnect_absorbing_feed,
  ``feedBytes_append,
  ``feedChunks_eq_concat,
  ``strict_vs_compat_framing_eq,
  ``strict_rejects_ambiguous_te,
  ``finishHeaders_strict_eq_compat,
  ``ambiguous_te_cl_separation,
  ``ambiguous_te_nonchunked_separation,
  ``body_size_bounded_from_init,
  ``completed_monotonic_feed,
  ``trimBytesWithSteps_spec,
  ``findByteWithSteps_spec,
  ``anyByteWithSteps_spec,
  ``splitByteWithSteps_spec,
  ``parseUint64DecWithSteps_spec,
  ``parseUint64HexWithSteps_spec,
  ``findFirstHeaderWithSteps_spec,
  ``findAllHeadersWithSteps_spec,
  ``classifyFramingWithSteps_spec,
  ``buildReplyWithSteps_spec,
  ``finishHeadersWithSteps_spec,
  ``processControlLineWithSteps_spec,
  ``processHeaderLineWithSteps_spec,
  ``processChunkSizeLineWithSteps_spec,
  ``stepByteWithSteps_spec,
  ``feedBytesWithSteps_spec,
  ``feedBytesWithSteps_from_init_spec,
  ``feedChunksWithSteps_from_init_spec,
  ``httpMemoryWf_from_init,
  ``http_state_memory_bounds,
  ``http_core_limit_bounds,
  ``http_header_only_working_bytes_bound,
  ``http_server_default_working_bytes_bound,
  ``http_max_header_count_tight,
  ``http_max_headers_parse_steps_bound,
  ``http_max_control_line_steps_bound,
  ``http_max_chunk_size_line_steps_bound,
  ``http_max_header_count_bound,
  ``http_max_request_working_bytes_bound
]

private def exportedBounds : List BoundSpec := [
  boundCondLe2 "max_headers_parse_steps" http_max_headers_parse_steps_bound,
  boundCondLe2 "max_control_line_steps" http_max_control_line_steps_bound,
  boundCondLe2 "max_chunk_size_line_steps" http_max_chunk_size_line_steps_bound,
  boundLe1Tight "max_header_count" http_max_header_count_bound http_max_header_count_tight,
  boundLe2 "max_header_only_working_bytes" http_header_only_working_bytes_bound,
  boundLe2 "max_request_working_bytes" http_max_request_working_bytes_bound,
  boundCondLe2 "max_server_default_working_bytes" http_server_default_working_bytes_bound
]

#guard validateSpecs exportedBounds exportedTheorems

private def benchMemCheck : BenchMemSpec := {
  id := "lean_http_parse_mem:httpserver"
  model := "httpserver"
  prefixes := ["http_parse_"]
  bound := "max_request_working_bytes"
  desc := "Live httpserver http_parse_* peak_mib vs Lean max_request_working_bytes"
}

#guard validateBenchMemSpec benchMemCheck exportedBounds

def main (args : List String) : IO UInt32 :=
  runCostBoundsMain "httpserverlink" {
    pkg := "lean/http_parse"
    theorems := exportedTheorems
    constants := [
      ("max_headers_size", maxHeadersSize),
      ("max_body_size", maxBodySize),
      ("min_request_line_length", minRequestLineLen),
      ("min_header_line_bytes", MIN_HEADER_LINE_BYTES),
      ("max_header_count", MAX_HEADER_COUNT),
      ("default_http_threads", DEFAULT_HTTP_THREADS),
      ("default_http_workqueue", DEFAULT_HTTP_WORKQUEUE),
      ("default_http_server_timeout", DEFAULT_HTTP_SERVER_TIMEOUT),
      ("default_max_http_connections", DEFAULT_MAX_HTTP_CONNECTIONS),
      ("http_recv_buf_size", HTTP_RECV_BUF_SIZE),
      ("header_entry_overhead_bytes", HEADER_ENTRY_OVERHEAD_BYTES),
      ("control_line_slope", CONTROL_LINE_SLOPE),
      ("control_line_const", CONTROL_LINE_CONST),
      ("header_line_slope", HEADER_LINE_SLOPE),
      ("header_line_const", HEADER_LINE_CONST),
      ("chunk_size_line_slope", CHUNK_SIZE_LINE_SLOPE),
      ("chunk_size_line_const", CHUNK_SIZE_LINE_CONST),
      ("finish_headers_hdr_slope", FINISH_HEADERS_HDR_SLOPE),
      ("finish_headers_const", FINISH_HEADERS_CONST),
      ("reply_const_steps", REPLY_CONST_STEPS),
      ("feed_byte_slope", FEED_BYTE_SLOPE)
    ]
    bounds := exportedBounds
    coreConstChecks := [
      .eq "lean_http_parse_core:max_headers_size" "bytes" "bytes" "constants.max_headers_size" "core.max_headers_size"
        "Lean http_parse max_headers_size == Live Core max_headers_size",
      .eq "lean_http_parse_core:max_body_size" "bytes" "bytes" "constants.max_body_size" "core.max_body_size"
        "Lean http_parse max_body_size == Live Core max_body_size",
      .eq "lean_http_parse_core:min_request_line_length" "bytes" "bytes" "constants.min_request_line_length" "core.min_request_line_length"
        "Lean http_parse min_request_line_length == Live Core min_request_line_length",
      .eq "lean_http_parse_core:default_http_threads" "threads" "threads" "constants.default_http_threads" "core.default_http_threads"
        "Lean http_parse default_http_threads == Live Core DEFAULT_HTTP_THREADS",
      .eq "lean_http_parse_core:default_http_workqueue" "requests" "requests" "constants.default_http_workqueue" "core.default_http_workqueue"
        "Lean http_parse default_http_workqueue == Live Core DEFAULT_HTTP_WORKQUEUE",
      .eq "lean_http_parse_core:default_http_server_timeout" "seconds" "s" "constants.default_http_server_timeout" "core.default_http_server_timeout"
        "Lean http_parse default_http_server_timeout == Live Core DEFAULT_HTTP_SERVER_TIMEOUT",
      .eq "lean_http_parse_core:default_max_http_connections" "connections" "conns" "constants.default_max_http_connections" "core.default_max_http_connections"
        "Lean http_parse default_max_http_connections == Live Core DEFAULT_MAX_HTTP_CONNECTIONS"
    ]
    benchMemCheck := some benchMemCheck
  } args
