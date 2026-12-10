import Proofs.BlsG1Uncompress.X86StandardParserActual
import Proofs.BlsG1Uncompress.X86FiniteInput

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Uncompress.X86_64
open X86 Crypto.Baseline
open Crypto.BlsFpFromBytes.StandardX86_64
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.X86_64 (byteView byteView_read byteView_read64 byteView_write64)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta write64_cells_outside)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

/-- The parser call link write preserves its entire copied input. -/
theorem standard_parser_entry_input {base : Val} (s : Cpu)
    (pc : s.rip = base + 0x17e#64) (live : s.ms = none)
    (target : canonical (standardParseAt base) = true)
    (sourceValid : (⟨s.regs.get .rsp + 144#64, 48⟩ : Region).Valid)
    (linkValid : (⟨s.regs.get .rsp - 8#64, 8⟩ : Region).Valid)
    (separate : (⟨s.regs.get .rsp - 8#64, 8⟩ : Region).Disjoint ⟨s.regs.get .rsp + 144#64, 48⟩) :
    readLimbs (standardParserEntryState s).mem (inputRegion (standardParserEntryState s)).base =
      readWords (byteView s.mem) (s.regs.get .rsp + 144#64) := by
  have effect := standard_parser_entry_effect s pc live target
  have regions := standard_parser_entry_regions s pc live target
  rw [regions.1]
  change readLimbs (standardParserEntryState s).mem (s.regs.get .rsp + 144#64) = _
  rw [effect.2.2.2.2.2.2.2.1]
  have view (m : Mem) (a : Val) : readLimbs m a = readWords (byteView m) a := by
    simp [readLimbs, readWords, byteView_read64]
  rw [view, byteView_write64]
  have word (i : Fin 6) :
      ((byteView s.mem).write64 (s.regs.get .rsp - 8#64) (base + 0x18f#64)).read64
        (s.regs.get .rsp + 144#64 + BitVec.ofNat 64 (8 * i.val)) =
      (byteView s.mem).read64 (s.regs.get .rsp + 144#64 + BitVec.ofNat 64 (8 * i.val)) := by
    apply read64_eq_of_cells
    intro j
    have src : (⟨s.regs.get .rsp + 144#64, 48⟩ : Region).Contains
        (s.regs.get .rsp + 144#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) := by
      simpa only [BitVec.ofNat_add, BitVec.add_assoc] using
        caller_region_contains_offset _ sourceValid (8 * i.val + j.val) (by change 8 * i.val + j.val < 48; have := i.isLt; have := j.isLt; omega)
    have outside : ¬ (⟨s.regs.get .rsp - 8#64, 8⟩ : Region).Contains
        (s.regs.get .rsp + 144#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) := by
      intro inside
      exact separate _ ⟨inside, src⟩
    exact write64_cells_outside _ _ _ _ (caller_outside_delta _ linkValid _ outside)
  have a := word 0
  have b := word 1
  have c := word 2
  have d := word 3
  have e := word 4
  have f := word 5
  simp [readWords] at a b c d e f ⊢
  exact ⟨a, b, c, d, e, f⟩

/-- The actual ADX child receives the copied encoding with the three header
    bits removed, including for malformed encodings. -/
theorem standard_parser_masked_input {base : Val} (s : Cpu)
    (live : s.ms = none)
    (readable : (Crypto.BlsG1Neg.copyRegion (s.regs.get .rbx) 6).Valid)
    (writable : (Crypto.BlsG1Neg.copyRegion (maskedArea s) 6).Valid)
    (disjoint : (Crypto.BlsG1Neg.copyRegion (s.regs.get .rbx) 6).Disjoint
      (Crypto.BlsG1Neg.copyRegion (maskedArea s) 6))
    (pc : (step clearFlags (Crypto.ChaCha20.X86_64.execute encodingCopy s)).rip = base + 0x17e#64)
    (target : canonical (standardParseAt base) = true)
    (sourceValid : (⟨(step clearFlags (Crypto.ChaCha20.X86_64.execute encodingCopy s)).regs.get .rsp + 144#64, 48⟩ : Region).Valid)
    (linkValid : (⟨(step clearFlags (Crypto.ChaCha20.X86_64.execute encodingCopy s)).regs.get .rsp - 8#64, 8⟩ : Region).Valid)
    (separate : (⟨(step clearFlags (Crypto.ChaCha20.X86_64.execute encodingCopy s)).regs.get .rsp - 8#64, 8⟩ : Region).Disjoint
      ⟨(step clearFlags (Crypto.ChaCha20.X86_64.execute encodingCopy s)).regs.get .rsp + 144#64, 48⟩) :
    (readLimbs (standardParserEntryState (step clearFlags (Crypto.ChaCha20.X86_64.execute encodingCopy s))).mem
      (inputRegion (standardParserEntryState (step clearFlags (Crypto.ChaCha20.X86_64.execute encodingCopy s)))).base).bytes =
      (readWords (byteView s.mem) (s.regs.get .rbx)).bytes.set 0
        ((readWords (byteView s.mem) (s.regs.get .rbx)).bytes[0] &&& 0x1f) := by
  let t := Crypto.ChaCha20.X86_64.execute encodingCopy s
  have copied := copy_encoding s live readable writable disjoint
  change EncodingCopied s t at copied
  have clear := clear_effect t copied.live
  have sp : (step clearFlags t).regs.get .rsp = s.regs.get .rsp := by
    rw [clear.2.1, copied.stack]
  have atChild := standard_parser_entry_input (step clearFlags t) pc clear.2.2.1 target sourceValid linkValid separate
  change (readLimbs (standardParserEntryState (step clearFlags t)).mem _).bytes = _
  rw [atChild, sp]
  exact masked_encoding s live readable writable disjoint

/-- One valid enclosing stack interval establishes both parser ranges and
    their separation at the call site. -/
theorem standard_parser_input_geometry (s : Cpu)
    (frame : (⟨s.regs.get .rsp - 176#64, 368⟩ : Region).Valid) :
    (⟨s.regs.get .rsp + 144#64, 48⟩ : Region).Valid ∧
    (⟨s.regs.get .rsp - 8#64, 8⟩ : Region).Valid ∧
    (⟨s.regs.get .rsp - 8#64, 8⟩ : Region).Disjoint ⟨s.regs.get .rsp + 144#64, 48⟩ := by
  let region : Region := ⟨s.regs.get .rsp - 176#64, 368⟩
  have valid : region.Valid := frame
  have source := Crypto.BlsFpCanonical.X86_64.within region valid 320 48 (by decide) (by change 320 + 48 ≤ 368; decide)
  have link := Crypto.BlsFpCanonical.X86_64.within region valid 168 8 (by decide) (by change 168 + 8 ≤ 368; decide)
  have sourceAddr : region.base + 320#64 = s.regs.get .rsp + 144#64 := by dsimp [region]; bv_omega
  have linkAddr : region.base + 168#64 = s.regs.get .rsp - 8#64 := by dsimp [region]; bv_omega
  have bound : region.base.toNat + 368 ≤ 2 ^ 64 := valid
  have sourceNat : (s.regs.get .rsp + 144#64).toNat = region.base.toNat + 320 := by
    rw [← sourceAddr, BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat, Nat.reduceMod, Nat.mod_eq_of_lt (by omega : region.base.toNat + 320 < 2 ^ 64)]
  have linkNat : (s.regs.get .rsp - 8#64).toNat = region.base.toNat + 168 := by
    rw [← linkAddr, BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat, Nat.reduceMod, Nat.mod_eq_of_lt (by omega : region.base.toNat + 168 < 2 ^ 64)]
  refine ⟨?_, ?_, ?_⟩
  · simpa only [BitVec.ofNat_eq_ofNat, sourceAddr] using source.1
  · simpa only [BitVec.ofNat_eq_ofNat, linkAddr] using link.1
  · intro p ⟨one, two⟩
    change (s.regs.get .rsp - 8#64).toNat ≤ p.toNat ∧ p.toNat < (s.regs.get .rsp - 8#64).toNat + 8 at one
    change (s.regs.get .rsp + 144#64).toNat ≤ p.toNat ∧ p.toNat < (s.regs.get .rsp + 144#64).toNat + 48 at two
    omega

end Crypto.BlsG1Uncompress.X86_64
