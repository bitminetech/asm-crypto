import Proofs.BlsG1Uncompress.X86ADXParserEntry
import Proofs.BlsG1Uncompress.X86StandardArguments

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Uncompress.X86_64
open X86 Crypto.Baseline
open Crypto.BlsFpFromBytes.StandardADXX86_64
open Crypto.BlsFpCanonical.X86_64 (stack)
open Crypto.ChaCha20.X86_64 (execute)

def adxParserEntryState (s : Cpu) : Cpu :=
  step adxParserCall (step adxParserSecond (step adxParserFirst s))

/-- Exact ABI arguments and link word at the real ADX parser call site. -/
theorem adx_parser_entry_effect {base : Val} (s : Cpu)
    (pc : s.rip = base + 0x17e#64) (live : s.ms = none)
    (target : canonical (adxParseAt base) = true) :
    (adxParserEntryState s).rip = adxParseAt base ∧
    (adxParserEntryState s).regs.get .rdi = s.regs.get .rsp + 144#64 ∧
    (adxParserEntryState s).regs.get .rsi = s.regs.get .rsp ∧
    (adxParserEntryState s).regs.get .rsp = s.regs.get .rsp - 8#64 ∧
    (adxParserEntryState s).regs.get .rbx = s.regs.get .rbx ∧
    (adxParserEntryState s).regs.get .rbp = s.regs.get .rbp ∧
    (adxParserEntryState s).regs.get .r12 = s.regs.get .r12 ∧
    (adxParserEntryState s).mem = s.mem.writeSize .q (s.regs.get .rsp - 8#64) (base + 0x18f#64) ∧
    (adxParserEntryState s).ms = none := by
  let ready := execute standardParserArgs s
  have prepared := standard_parser_prepared s live
  change ParserPrepared s ready at prepared
  have same : ready = step adxParserSecond (step adxParserFirst s) := rfl
  have atpc : ready.rip = base + 0x18a#64 := by rw [prepared.pc, pc, BitVec.add_assoc]; rfl
  have call := adx_parse_call_effect ready atpc prepared.live target
  change step adxParserCall ready = _ at call
  simp only [adxParserEntryState, ← same]
  rw [call]
  simp (config := {decide := true}) [Regs.get_set_ne, prepared.source, prepared.result, prepared.stack,
    prepared.input, prepared.output, prepared.header, prepared.memory, prepared.live]

end Crypto.BlsG1Uncompress.X86_64
