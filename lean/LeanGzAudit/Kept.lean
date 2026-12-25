-- SPDX-License-Identifier: MIT
import LeanGz

/-!
# The promises that are kept

One theorem for each list of promises in `LeanGz.Promises` that is proved: of the core that
runs, or of the specification for the lists that are about it alone. A list appears
here whole or not at all. The audit in `LeanGzAudit.Audit` counts them, and names those
still open.
-/

namespace LeanGzAudit

open LeanGz

/-- What the simple encoder makes decodes to what it was given, in both formats. -/
theorem encoder_round_trips : Encoder.Promise :=
  ⟨inflate_deflateStored, gunzip_gzipStored⟩

/-- Each symbol's word reads back as that symbol. -/
theorem codes_unambiguous : Codes.Promise := codes_keep

/-- The CRC-32 that runs keeps its list. -/
theorem crc32_core : Crc32.Promise crc32Checksum := crc32_keeps

/-- The DEFLATE decoder that runs keeps its list. -/
theorem inflate_core : Inflate.Promise inflateDecoder := inflate_keeps

/-- The gzip decoder that runs keeps its list. -/
theorem gzip_core : Gzip.Promise gunzipDecoder := gunzip_keeps

end LeanGzAudit
