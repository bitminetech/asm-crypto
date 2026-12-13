import Proofs.KzgShiftVals.RISCVLoopState
import Proofs.KzgShiftVals.RISCVFrame

set_option autoImplicit false

namespace Crypto.Kzg.ShiftVals.RISCV64

open Crypto.Baseline (Region)
open Crypto.RISCV64 (CPU Addr)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint stackRegion_slice)
open Crypto.Kzg.ShiftVals.RISCV64.Frame (frameBase frame_words)
open Crypto.Kzg.ShiftVals.ARM64 (MemoryChange write_words)

theorem saved_slice (s : CPU) : regionSlice (stackArea s) 144 112 = savedArea s :=
  stackRegion_slice _ _ _ _ (by decide)

theorem saved_member {base : Addr} (c : Invocation base) (p : Addr)
    (member : (savedArea c.cpu).Contains p) : (stackArea c.cpu).Contains p := by
  rw [← saved_slice] at member
  exact regionSlice_inside _ _ _ (stack_valid c) (by change 144 + 112 ≤ 256; decide) p member

theorem saved_power_separate {base : Addr} (c : Invocation base) :
    (localPower c.cpu).Disjoint (savedArea c.cpu) := by
  rw [← saved_slice, ← power_slice]
  exact regionSlices_disjoint _ _ _ _ _ (stack_valid c) (by decide) (by change 144 + 112 ≤ 256; decide)

theorem saved_child_separate {base : Addr} (c : Invocation base) :
    (childArea c.cpu).Disjoint (savedArea c.cpu) := by
  have child : regionSlice (stackArea c.cpu) 0 80 = childArea c.cpu := by simp [regionSlice, childArea]
  rw [← saved_slice, ← child]
  exact regionSlices_disjoint _ _ _ _ _ (stack_valid c) (by decide) (by change 144 + 112 ≤ 256; decide)

theorem saved_temporary_separate {base : Addr} (c : Invocation base) :
    (temporaryArea c.cpu).Disjoint (savedArea c.cpu) := by
  rw [← saved_slice, ← temporary_slice]
  exact regionSlices_disjoint _ _ _ _ _ (stack_valid c) (by decide) (by change 144 + 112 ≤ 256; decide)

theorem saved_values_separate {base : Addr} (c : Invocation base) {i : Nat} (inside : i < c.n) :
    (savedArea c.cpu).Disjoint (scalarArea c i) :=
  fun p pair => c.stackValues p ⟨saved_member c p pair.1, scalar_inside c inside p pair.2⟩

theorem saved_memory {base : Addr} (c : Invocation base) :
    MemoryChange c.cpu.mem (entered c.cpu).mem (savedArea c.cpu).Contains := by
  have address : frameBase c.cpu + 64#64 = (savedArea c.cpu).base := by
    change c.cpu.reg 2#5 - 176#64 + 64#64 = c.cpu.reg 2#5 - 112#64
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have room : (⟨(savedArea c.cpu).base, 104⟩ : Region).Valid := by
    have h := regionSlice_valid (stackArea c.cpu) 144 112 (stack_valid c) (by change 144 + 112 ≤ 256; decide)
    rw [saved_slice] at h
    change (savedArea c.cpu).base.toNat + 112 ≤ 2 ^ 64 at h
    change (savedArea c.cpu).base.toNat + 104 ≤ 2 ^ 64
    omega
  rw [(enter_fields c.cpu).memory, frame_words, address]
  apply (write_words _ _ 13 _ room).weaken
  intro p member
  change (savedArea c.cpu).base.toNat ≤ p.toNat ∧ p.toNat < (savedArea c.cpu).base.toNat + 104 at member
  change (savedArea c.cpu).base.toNat ≤ p.toNat ∧ p.toNat < (savedArea c.cpu).base.toNat + 112
  exact ⟨member.1, by omega⟩

end Crypto.Kzg.ShiftVals.RISCV64
