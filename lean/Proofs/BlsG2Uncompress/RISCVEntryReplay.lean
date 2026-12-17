import Proofs.BlsG2Uncompress.RISCVCaptureReplay

namespace Crypto.BlsG2Uncompress.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

def entryLoaded (s : CPU) : CPU := execute [readHeader] (execute capture s)

theorem entry_paired {base : Addr} (s t : CPU) (pcS : s.pc = base) (pcT : t.pc = base)
    (stack : s.reg 2#5 = t.reg 2#5) (input : s.reg 10#5 = t.reg 10#5)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t)
    (grantS : ∀ slot ∈ frameSlots,
      (Access.write (reservedStack s 400 + savedOffset 400 slot) .double).permitted s.mem = true)
    (grantT : ∀ slot ∈ frameSlots,
      (Access.write (reservedStack t 400 + savedOffset 400 slot) .double).permitted t.mem = true)
    (readS : (Access.read ((execute capture s).reg 9#5) .byte).permitted (execute capture s).mem = true)
    (readT : (Access.read ((execute capture t).reg 9#5) .byte).permitted (execute capture t).mem = true) :
    ∃ events, events.length ≤ 200 ∧ Replay base s events (entryLoaded s) ∧ Replay base t events (entryLoaded t) := by
  obtain ⟨events, eventsLen, firstS, firstT⟩ := capture_paired s t pcS pcT stack imageS imageT entryS entryT grantS grantT
  obtain ⟨imageS', entryS'⟩ := firstS.keeps_code imageS entryS
  obtain ⟨imageT', entryT'⟩ := firstT.keeps_code imageT entryT
  have afterS : (execute capture s).pc = base + 0x20#64 := by
    rw [(capture_effect s).pc, pcS]
  have afterT : (execute capture t).pc = base + 0x20#64 := by
    rw [(capture_effect t).pc, pcT]
  have afterInput : (execute capture s).reg 9#5 = (execute capture t).reg 9#5 := by
    rw [(capture_effect s).input, (capture_effect t).input, input]
  obtain ⟨more, moreLen, secondS, secondT⟩ := header_load_paired _ _ afterS afterT afterInput
    imageS' imageT' entryS' entryT' readS readT
  exact ⟨events ++ more, (by simp only [List.length_append]; omega), firstS.append secondS, firstT.append secondT⟩


structure EntryFacts (s : CPU) : Prop where
  pc : (entryLoaded s).pc = s.pc + 36#64
  stack : (entryLoaded s).reg 2#5 = s.reg 2#5 - 512#64
  input : (entryLoaded s).reg 9#5 = s.reg 10#5
  output : (entryLoaded s).reg 18#5 = s.reg 11#5
  header : (entryLoaded s).reg 19#5 = ((execute capture s).mem.read8 (s.reg 10#5)).zeroExtend 64
  memory : (entryLoaded s).mem = (execute capture s).mem

theorem entry_facts (s : CPU) : EntryFacts s := by
  have saved := capture_effect s
  have head := read_header (execute capture s)
  constructor
  · exact head.pc.trans (by rw [saved.pc, BitVec.add_assoc]; rfl)
  · exact head.stack.trans saved.stack
  · exact head.input.trans saved.input
  · exact head.output.trans saved.output
  · exact head.value.trans (by rw [saved.input])
  · exact head.memory

theorem entry_public (s t : CPU) (same : Crypto.Poly1305.RISCV64.PublicFlow [0#5, 2#5, 10#5, 11#5] s t)
    (header : (execute capture s).mem.read8 (s.reg 10#5) = (execute capture t).mem.read8 (t.reg 10#5)) :
    Crypto.Poly1305.RISCV64.PublicFlow [0#5, 2#5, 9#5, 18#5, 19#5] (entryLoaded s) (entryLoaded t) := by
  have a := entry_facts s
  have b := entry_facts t
  refine ⟨a.pc.trans ((congrArg (· + 36#64) same.pc).trans b.pc.symm), ?_⟩
  intro r member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
  · exact a.stack.trans ((congrArg (· - 512#64) (same.regs 2#5 (by decide))).trans b.stack.symm)
  · exact a.input.trans ((same.regs 10#5 (by decide)).trans b.input.symm)
  · exact a.output.trans ((same.regs 11#5 (by decide)).trans b.output.symm)
  · exact a.header.trans ((congrArg (BitVec.zeroExtend 64) header).trans b.header.symm)


def captureSavedRegion (s : CPU) : Crypto.Baseline.Region :=
  ⟨Crypto.Poly1305.RISCV64.savedBase s, 104⟩

theorem capture_preserves_outside (s : CPU) (p : Addr)
    (valid : (captureSavedRegion s).Valid) (outside : ¬(captureSavedRegion s).Contains p) :
    (execute capture s).mem.cells p = s.mem.cells p := by
  rw [(capture_effect s).memory]
  apply Crypto.HMACSHA256.ARM64.writeWords_outside
  exact Crypto.ARM64.Imported.caller_outside_delta (captureSavedRegion s) valid p outside

theorem capture_read_outside (s : CPU) (p : Addr)
    (valid : (captureSavedRegion s).Valid) (outside : ¬(captureSavedRegion s).Contains p) :
    (execute capture s).mem.read8 p = s.mem.read8 p :=
  Crypto.ARM64.Imported.read8_of_cell p (capture_preserves_outside s p valid outside)

theorem entry_header_of_input (s : CPU)
    (valid : (captureSavedRegion s).Valid) (outside : ¬(captureSavedRegion s).Contains (s.reg 10#5)) :
    (entryLoaded s).reg 19#5 = (s.mem.read8 (s.reg 10#5)).zeroExtend 64 := by
  rw [(entry_facts s).header, capture_read_outside s _ valid outside]

#print axioms entry_paired
#print axioms entry_facts
#print axioms entry_public
#print axioms capture_preserves_outside
#print axioms capture_read_outside
#print axioms entry_header_of_input

end Crypto.BlsG2Uncompress.RISCV64
