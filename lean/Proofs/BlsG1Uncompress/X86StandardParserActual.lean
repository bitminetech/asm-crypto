import Proofs.BlsG1Uncompress.X86StandardParserComposed
import Proofs.BlsG1Uncompress.X86StandardArguments

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Uncompress.X86_64
open X86 Crypto.Baseline
open Crypto.BlsFpFromBytes.StandardX86_64
open Crypto.BlsFpCanonical.X86_64 (stack wideStack)
open Crypto.ChaCha20.X86_64 (execute)

theorem standard_parse_call_effect {base : Val} (s : Cpu)
    (pc : s.rip = base + 0x18a#64) (live : s.ms = none)
    (canonicalTarget : canonical (standardParseAt base) = true) :
    step CallSite.parse.call s = { s with
      regs := s.regs.set .rsp (s.regs.get .rsp - 8#64)
      mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) (base + 0x18f#64)
      rip := standardParseAt base } := by
  have resume : s.rip + 5#64 = base + 0x18f#64 := by rw [pc, BitVec.add_assoc]; rfl
  have dest : s.rip + 5#64 + BitVec.ofInt 64 (Crypto.BlsG1Uncompress.x86FromBytesDelta - 0x18a - 5) = standardParseAt base := by
    rw [resume]
    simp only [standardParseAt, Crypto.BlsG1Uncompress.x86FromBytesDelta, BitVec.add_assoc]
    bv_omega
  change step ⟨.call (.rel (BitVec.ofInt 64 (Crypto.BlsG1Uncompress.x86FromBytesDelta - 0x18a - 5))), 5⟩ s = _
  rw [step_call_rel _ live (by rw [dest]; exact canonicalTarget), dest, resume]
  rfl

def standardParserEntryState (s : Cpu) : Cpu :=
  step CallSite.parse.call (execute standardParserArgs s)

/-- Exact ABI arguments and link word at the baseline parser call site. -/
theorem standard_parser_entry_effect {base : Val} (s : Cpu)
    (pc : s.rip = base + 0x17e#64) (live : s.ms = none)
    (target : canonical (standardParseAt base) = true) :
    (standardParserEntryState s).rip = standardParseAt base ∧
    (standardParserEntryState s).regs.get .rdi = s.regs.get .rsp + 144#64 ∧
    (standardParserEntryState s).regs.get .rsi = s.regs.get .rsp ∧
    (standardParserEntryState s).regs.get .rsp = s.regs.get .rsp - 8#64 ∧
    (standardParserEntryState s).regs.get .rbx = s.regs.get .rbx ∧
    (standardParserEntryState s).regs.get .rbp = s.regs.get .rbp ∧
    (standardParserEntryState s).regs.get .r12 = s.regs.get .r12 ∧
    (standardParserEntryState s).mem = s.mem.writeSize .q (s.regs.get .rsp - 8#64) (base + 0x18f#64) ∧
    (standardParserEntryState s).ms = none := by
  let ready := execute standardParserArgs s
  have prepared := standard_parser_prepared s live
  change ParserPrepared s ready at prepared
  have same : ready = execute standardParserArgs s := rfl
  have atpc : ready.rip = base + 0x18a#64 := by rw [prepared.pc, pc, BitVec.add_assoc]; rfl
  have call := standard_parse_call_effect ready atpc prepared.live target
  change step CallSite.parse.call ready = _ at call
  simp only [standardParserEntryState, ← same]
  rw [call]
  simp (config := {decide := true}) [Regs.get_set_ne, prepared.source, prepared.result, prepared.stack,
    prepared.input, prepared.output, prepared.header, prepared.memory, prepared.live]

theorem standard_parser_entry_regions {base : Val} (s : Cpu)
    (pc : s.rip = base + 0x17e#64) (live : s.ms = none)
    (target : canonical (standardParseAt base) = true) :
    inputRegion (standardParserEntryState s) = ⟨s.regs.get .rsp + 144#64, 48⟩ ∧
    outputRegion (standardParserEntryState s) = ⟨s.regs.get .rsp, 48⟩ ∧
    wideStack (standardParserEntryState s) = ⟨s.regs.get .rsp - 176#64, 176⟩ ∧
    ownedStack (standardParserEntryState s) = ⟨s.regs.get .rsp - 176#64, 168⟩ ∧
    linkageRegion (standardParserEntryState s) = ⟨s.regs.get .rsp - 8#64, 8⟩ := by
  have facts := standard_parser_entry_effect s pc live target
  have inp := facts.2.1
  have out := facts.2.2.1
  have sp := facts.2.2.2.1
  simp only [inputRegion, outputRegion, wideStack, ownedStack, linkageRegion, stack, inp, out, sp]
  have addr : s.regs.get .rsp - 8#64 - 168#64 = s.regs.get .rsp - 176#64 := by bv_omega
  simp [addr]

end Crypto.BlsG1Uncompress.X86_64
