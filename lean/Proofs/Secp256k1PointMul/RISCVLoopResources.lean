import Proofs.Secp256k1PointMul.RISCVSelectRound

namespace Crypto.Secp256k1.PointMul.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint stackRegion_slice)
open Crypto.P256.PointLoad (read_limbs_on)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Baseline (Region)

set_option maxRecDepth 15000

theorem nested_slot (s : CPU) : nestedArea s = regionSlice (workspace s) 0 592 := by
  unfold nestedArea workspace
  rw [stackRegion_slice _ _ _ _ (by decide)]
  change (⟨s.reg 2#5 - 592#64, 592⟩ : Region) = ⟨s.reg 2#5 + 288#64 - 880#64, 592⟩
  congr 1
  bv_omega

theorem returned_slot (s : CPU) (c : Child) :
    (⟨s.reg 2#5 + BitVec.ofNat 64 c.outOffset, 96⟩ : Region) = pointSlot s c.outOffset := by
  exact congrArg (fun p => (⟨p, 96⟩ : Region)) (pointSlot_base s c.outOffset).symm

theorem Returned.outside_work {base : Addr} {c : Child} {s t : CPU}
    (h : Returned base c s t) (w : Work base s) (p : Addr) (away : ¬(workspace s).Contains p) :
    t.mem.cells p = s.mem.cells p := by
  apply h.outside p
  · rw [nested_slot]
    exact fun hit => away (regionSlice_inside _ _ _ w.readable.valid (by change 592 ≤ 880; decide) p hit)
  · rw [returned_slot]
    exact fun hit => away (regionSlice_inside _ _ _ w.readable.valid
      (by cases c <;> change _ ≤ 880 <;> decide) p hit)

theorem point_stable {s t : CPU} {r : Region} (valid : r.Valid) (len : r.bytes = 96)
    (frame : ∀ p, r.Contains p → t.mem.cells p = s.mem.cells p) :
    PointAdd.RISCV64.pointAt t r.base = PointAdd.RISCV64.pointAt s r.base := by
  have a := read_limbs_on valid frame 0 (by rw [len] <;> decide)
  have b := read_limbs_on valid frame 32 (by rw [len] <;> decide)
  have c := read_limbs_on valid frame 64 (by rw [len] <;> decide)
  unfold PointAdd.RISCV64.pointAt
  simp only [BitVec.add_zero] at a
  simp only [show ∀ m p, readLimbs m p = Crypto.P256.ModAdd.ARM64.readLimbs m p from fun _ _ => rfl]
  rw [a, b, c]

theorem Returned.keeps_base {base : Addr} {c : Child} {s t : CPU}
    (h : Returned base c s t) (w : Work base s) : copiedBase t = copiedBase s := by
  have addr : (pointSlot s 192).base = s.reg 2#5 + 192#64 := pointSlot_base s 192
  unfold copiedBase
  rw [h.stack, ← addr]
  apply point_stable (read_slot w 784 96 (by decide)).valid rfl
  intro p hit
  have a : (regionSlice (workspace s) 0 592).Disjoint (pointSlot s 192) :=
    regionSlices_disjoint _ 0 592 784 96 w.readable.valid (by decide) (by change 880 ≤ 880; decide)
  have b : (pointSlot s c.outOffset).Disjoint (pointSlot s 192) :=
    regionSlices_disjoint _ (592 + c.outOffset) 96 784 96 w.readable.valid
      (by cases c <;> decide) (by change 880 ≤ 880; decide)
  exact h.outside p (fun here => a p ⟨nested_slot s ▸ here, hit⟩)
    (fun here => b p ⟨returned_slot s c ▸ here, hit⟩)

theorem RoundSelection.keeps_base {base : Addr} {s t : CPU} {i : Fin 256}
    (h : RoundSelection base s t i) (w : Work base s) : copiedBase t = copiedBase s := by
  have addr : (pointSlot s 192).base = s.reg 2#5 + 192#64 := pointSlot_base s 192
  unfold copiedBase
  rw [h.frame.stack, ← addr]
  apply point_stable (read_slot w 784 96 (by decide)).valid rfl
  intro p hit
  have apart : (pointSlot s 0).Disjoint (pointSlot s 192) :=
    regionSlices_disjoint _ 592 96 784 96 w.readable.valid (by decide) (by change 880 ≤ 880; decide)
  exact h.outside p (fun here => apart p ⟨here, hit⟩)

theorem RoundSelection.outside_work {base : Addr} {s t : CPU} {i : Fin 256}
    (h : RoundSelection base s t i) (w : Work base s) (p : Addr) (away : ¬(workspace s).Contains p) :
    t.mem.cells p = s.mem.cells p :=
  h.outside p (fun inside => away (regionSlice_inside _ 592 96 w.readable.valid
    (by change 688 ≤ 880; decide) p inside))

theorem WithScalar.after_replay {base : Addr} {s t : CPU} {events}
    (c : WithScalar s) (path : Replay (imagesAt base) s events t) (stack : t.reg 2#5 = s.reg 2#5)
    (scalar : t.reg 18#5 = s.reg 18#5)
    (frame : ∀ p, ¬(workspace s).Contains p → t.mem.cells p = s.mem.cells p) :
    WithScalar t ∧ scalarValue t = scalarValue s := by
  have same : scalarRegion t = scalarRegion s := by simp only [scalarRegion, scalar]
  have workspaceSame : workspace t = workspace s := by simp only [workspace, stack]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [same]
    refine ⟨c.readable.valid, fun p h => ?_⟩
    have allowed : (Access.read p .byte).permitted s.mem = true := by
      simpa [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one] using c.readable.read p h
    simpa [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one] using path.keeps_access _ allowed
  · rw [same]
    exact c.aligned
  · rw [same, workspaceSame]
    exact c.apart
  · unfold scalarValue
    rw [same]
    have stable := read_limbs_on c.readable.valid
      (fun p hit => frame p (fun inside => c.apart p ⟨inside, hit⟩)) 0 (by change 0 + 32 ≤ 32; decide)
    simp only [BitVec.add_zero] at stable
    simp only [show ∀ m p, readLimbs m p = Crypto.P256.ModAdd.ARM64.readLimbs m p from fun _ _ => rfl]
    rw [stable]

end Crypto.Secp256k1.PointMul.RISCV64
