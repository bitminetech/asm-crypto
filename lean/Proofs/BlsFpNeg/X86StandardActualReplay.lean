import Proofs.X86_64.FieldReplay
import Proofs.BlsFpNeg.X86StandardActualRules

namespace Crypto.BlsFpNeg.X86_64.Standard.ActualRules

abbrev loaded := Crypto.X86_64.FieldReplay.loaded
abbrev decodeAt := Crypto.X86_64.FieldReplay.decodeAt decodeChunk
abbrev fetch := Crypto.X86_64.FieldReplay.fetch decodeChunk
abbrev fetch_loaded := @Crypto.X86_64.FieldReplay.fetch_loaded decodeChunk
abbrev Replay := Crypto.X86_64.FieldReplay.Replay decodeChunk
abbrev ScheduledExecution := Crypto.X86_64.FieldReplay.ScheduledExecution decodeChunk

end Crypto.BlsFpNeg.X86_64.Standard.ActualRules
