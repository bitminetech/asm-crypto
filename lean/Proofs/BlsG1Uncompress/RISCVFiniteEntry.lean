import Proofs.BlsG1Uncompress.RISCVFiniteDispatch
import Proofs.BlsG1Uncompress.RISCVFiniteParserPlacement
import Proofs.BlsG1Uncompress.ARMBytes

set_option maxRecDepth 20000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsG1Uncompress.ARM64 (readMemoryBytes read_word_bytes)
open Crypto.BlsFpNeg.ARM64 (readWords)

def finiteEntry (s : CPU) : CPU := afterInfinity (entryLoaded s)

structure EntryAccess (s : CPU) : Prop where
  stackWrite : ∀ slot ∈ frameSlots,
    (Access.write (reservedStack s 208 + savedOffset 208 slot) .double).permitted s.mem = true
  headerRead : (Access.read ((execute capture s).reg 9#5) .byte).permitted (execute capture s).mem = true
  savedValid : (captureSavedRegion s).Valid
  inputOutside : ∀ i < 48, ¬(captureSavedRegion s).Contains (s.reg 10#5 + BitVec.ofNat 64 i)

theorem finite_entry_state (s : CPU) :
    (finiteEntry s).reg 2#5 = s.reg 2#5 - 320#64 ∧
    (finiteEntry s).reg 9#5 = s.reg 10#5 ∧
    (finiteEntry s).reg 18#5 = s.reg 11#5 ∧
    (finiteEntry s).reg 19#5 = (entryLoaded s).reg 19#5 ∧
    (finiteEntry s).mem = (execute capture s).mem := by
  have f := entry_facts s
  have a := route_header .compressed (entryLoaded s)
  have b := route_header .infinity (afterCompressed (entryLoaded s))
  exact ⟨b.stack.trans (a.stack.trans f.stack), b.input.trans (a.input.trans f.input),
    b.output.trans (a.output.trans f.output), b.header.trans a.header, b.memory.trans (a.memory.trans f.memory)⟩

theorem saved_input_bytes (s : CPU) (access : EntryAccess s) :
    readMemoryBytes (execute capture s).mem (s.reg 10#5) = readMemoryBytes s.mem (s.reg 10#5) := by
  apply Vector.ext
  intro i fits
  simp only [readMemoryBytes, Vector.getElem_ofFn]
  rw [capture_read_outside s _ access.savedValid (access.inputOutside i fits)]

theorem finite_entry_encoding (base : Addr) (s : CPU) (access : EntryAccess s)
    (copy : FiniteCopyAccess (finiteEntry s)) :
    let entered := finiteParserEntered base (finiteEntry s)
    let input := readMemoryBytes s.mem (s.reg 10#5)
    (Crypto.BlsFpMul.RISCV64.readLimbs entered.mem
      (Crypto.BlsFpFromBytes.StandardRISCV64.inputRegion entered).base).bytes =
      input.set 0 (input[0] &&& 0x1f) := by
  dsimp only
  change (readWords (finiteParserEntered base (finiteEntry s)).mem
    ((finiteParserEntered base (finiteEntry s)).reg 10#5)).bytes = _
  rw [finite_parser_encoding base (finiteEntry s) copy, read_word_bytes]
  rw [(finite_entry_state s).2.1, (finite_entry_state s).2.2.2.2, saved_input_bytes s access]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem finite_entry_prepare_paired {base : Addr} (s t : CPU)
    (pcS : s.pc = base) (pcT : t.pc = base)
    (same : PublicFlow [0#5, 2#5, 10#5, 11#5] s t)
    (header : s.mem.read8 (s.reg 10#5) = t.mem.read8 (t.reg 10#5))
    (compressed : (s.mem.read8 (s.reg 10#5)).zeroExtend 64 &&& 128#64 ≠ 0#64)
    (finite : (s.mem.read8 (s.reg 10#5)).zeroExtend 64 &&& 64#64 = 0#64)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t)
    (accessS : EntryAccess s) (accessT : EntryAccess t)
    (copyS : FiniteCopyAccess (finiteEntry s)) (copyT : FiniteCopyAccess (finiteEntry t)) :
    ∃ front prepare, Replay base s front (finiteEntry s) ∧ Replay base t front (finiteEntry t) ∧
      Replay base (finiteEntry s) prepare (finiteParserEntered base (finiteEntry s)) ∧
      Replay base (finiteEntry t) prepare (finiteParserEntered base (finiteEntry t)) ∧
      PublicFlow [0#5, 2#5, 9#5, 18#5, 19#5] (finiteEntry s) (finiteEntry t) := by
  have outsideS := accessS.inputOutside 0 (by decide)
  have outsideT := accessT.inputOutside 0 (by decide)
  simp only [BitVec.add_zero] at outsideS outsideT
  have stableS := capture_read_outside s _ accessS.savedValid outsideS
  have stableT := capture_read_outside t _ accessT.savedValid outsideT
  have headers := stableS.trans (header.trans stableT.symm)
  obtain ⟨entered, frontS, frontT⟩ := entry_paired s t pcS pcT (same.regs 2#5 (by decide))
    (same.regs 10#5 (by decide)) imageS imageT entryS entryT
    accessS.stackWrite accessT.stackWrite accessS.headerRead accessT.headerRead
  obtain ⟨iS, eS⟩ := frontS.keeps_code imageS entryS
  obtain ⟨iT, eT⟩ := frontT.keeps_code imageT entryT
  have posS : (entryLoaded s).pc = base + 0x24#64 := by rw [(entry_facts s).pc, pcS]
  have posT : (entryLoaded t).pc = base + 0x24#64 := by rw [(entry_facts t).pc, pcT]
  have headS := entry_header_of_input s accessS.savedValid outsideS
  obtain ⟨dispatch, runS, runT, afterS, afterT, flow⟩ :=
    finite_dispatch_paired _ _ posS posT (entry_public s t same headers)
      (headS ▸ compressed) (headS ▸ finite) iS iT eS eT
  obtain ⟨jS, fS⟩ := runS.keeps_code iS eS
  obtain ⟨jT, fT⟩ := runT.keeps_code iT eT
  obtain ⟨prepare, parserS, parserT⟩ :=
    finite_parser_paired _ _ afterS afterT jS jT fS fT flow copyS copyT
  exact ⟨entered ++ dispatch, prepare, frontS.append runS, frontT.append runT, parserS, parserT, flow⟩

end Crypto.BlsG1Uncompress.RISCV64
