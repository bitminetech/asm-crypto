import Proofs.BlsFpSub.X86Code
import Proofs.X86_64.FieldReplay

namespace Crypto.BlsFpSub.X86_64

open X86
open Crypto.BlsFpNeg.X86_64 (LocalForm supported local_form_of)

set_option maxRecDepth 8192 in
theorem local_form (i : Instr) (member : i ∈ program) : LocalForm i := by
  have checked : program.all supported = true := by decide +kernel
  exact local_form_of (List.all_eq_true.mp checked i member)

abbrev loaded := Crypto.X86_64.FieldReplay.loaded
abbrev decodeAt := Crypto.X86_64.FieldReplay.decodeAt decodeChunk
abbrev fetch := Crypto.X86_64.FieldReplay.fetch decodeChunk
abbrev fetch_loaded := @Crypto.X86_64.FieldReplay.fetch_loaded decodeChunk
abbrev Replay := Crypto.X86_64.FieldReplay.Replay decodeChunk
abbrev ScheduledExecution := Crypto.X86_64.FieldReplay.ScheduledExecution decodeChunk

end Crypto.BlsFpSub.X86_64
