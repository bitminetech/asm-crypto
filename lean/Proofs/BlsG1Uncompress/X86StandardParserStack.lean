import Proofs.BlsG1Uncompress.X86StandardParserInput

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Uncompress.X86_64
open X86 Crypto.Baseline
open Crypto.BlsFpFromBytes.StandardX86_64
open Crypto.BlsFpCanonical.X86_64 (stack wideStack within)

private theorem windows_disjoint (outer : Region) (valid : outer.Valid)
    (a n b m : Nat) (bounds : b + m ≤ outer.bytes) (ordered : a + n ≤ b)
    (positive : 0 < m) :
    (⟨outer.base + BitVec.ofNat 64 a, n⟩ : Region).Disjoint
      ⟨outer.base + BitVec.ofNat 64 b, m⟩ := by
  have fits : outer.base.toNat + outer.bytes ≤ 2 ^ 64 := valid
  have aBound : a < 2 ^ 64 := by omega
  have bBound : b < 2 ^ 64 := by omega
  have aSum : outer.base.toNat + a < 2 ^ 64 := by omega
  have bSum : outer.base.toNat + b < 2 ^ 64 := by omega
  intro p ⟨left, right⟩
  change (outer.base + BitVec.ofNat 64 a).toNat ≤ p.toNat ∧
    p.toNat < (outer.base + BitVec.ofNat 64 a).toNat + n at left
  change (outer.base + BitVec.ofNat 64 b).toNat ≤ p.toNat ∧
    p.toNat < (outer.base + BitVec.ofNat 64 b).toNat + m at right
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt aBound,
    Nat.mod_eq_of_lt bBound, Nat.mod_eq_of_lt aSum, Nat.mod_eq_of_lt bSum] at left right
  omega

/-- Exact child stack, output and input are valid and pairwise disjoint in
    the wrapper stack interval at the actual parser call. -/
theorem standard_parser_stack_geometry {base : Val} (s : Cpu)
    (pc : s.rip = base + 0x17e#64) (live : s.ms = none)
    (target : canonical (standardParseAt base) = true)
    (frame : (⟨s.regs.get .rsp - 176#64, 368⟩ : Region).Valid) :
    (wideStack (standardParserEntryState s)).Valid ∧ (outputRegion (standardParserEntryState s)).Valid ∧
    (inputRegion (standardParserEntryState s)).Valid ∧
    (wideStack (standardParserEntryState s)).Disjoint (outputRegion (standardParserEntryState s)) ∧
    (wideStack (standardParserEntryState s)).Disjoint (inputRegion (standardParserEntryState s)) ∧
    (outputRegion (standardParserEntryState s)).Disjoint (inputRegion (standardParserEntryState s)) := by
  let r : Region := ⟨s.regs.get .rsp - 176#64, 368⟩
  have valid : r.Valid := frame
  have regions := standard_parser_entry_regions s pc live target
  have zero : r.base + BitVec.ofNat 64 0 = s.regs.get .rsp - 176#64 := by simp [r]
  have dst : r.base + BitVec.ofNat 64 176 = s.regs.get .rsp := by dsimp [r]; bv_omega
  have src : r.base + BitVec.ofNat 64 320 = s.regs.get .rsp + 144#64 := by dsimp [r]; bv_omega
  have w := within r valid 0 176 (by decide) (by change 0 + 176 ≤ 368; decide)
  have d := within r valid 176 48 (by decide) (by change 176 + 48 ≤ 368; decide)
  have i := within r valid 320 48 (by decide) (by change 320 + 48 ≤ 368; decide)
  have wd := windows_disjoint r valid 0 176 176 48 (by change 176 + 48 ≤ 368; decide) (by decide) (by decide)
  have wi := windows_disjoint r valid 0 176 320 48 (by change 320 + 48 ≤ 368; decide) (by decide) (by decide)
  have di := windows_disjoint r valid 176 48 320 48 (by change 320 + 48 ≤ 368; decide) (by decide) (by decide)
  rw [regions.1, regions.2.1, regions.2.2.1]
  simp only [zero, dst, src] at w d i wd wi di
  exact ⟨w.1, d.1, i.1, wd, wi, di⟩

theorem standard_parser_stack_alignment {base : Val} (s : Cpu)
    (pc : s.rip = base + 0x17e#64) (live : s.ms = none)
    (target : canonical (standardParseAt base) = true)
    (aligned : (s.regs.get .rsp).toNat % 16 = 0) :
    (stack (standardParserEntryState s)).toNat % 16 = 8 ∧
    (inputRegion (standardParserEntryState s)).base.toNat % 8 = 0 ∧
    (outputRegion (standardParserEntryState s)).base.toNat % 8 = 0 := by
  have effect := standard_parser_entry_effect s pc live target
  have regions := standard_parser_entry_regions s pc live target
  change ((standardParserEntryState s).regs.get .rsp).toNat % 16 = 8 ∧ _
  rw [effect.2.2.2.1, regions.1, regions.2.1]
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega

end Crypto.BlsG1Uncompress.X86_64
