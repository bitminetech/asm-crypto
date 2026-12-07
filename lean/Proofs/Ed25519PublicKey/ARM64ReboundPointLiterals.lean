import Proofs.Ed25519PublicKey.ARM64ReboundMulReference
import Proofs.Ed25519PublicKey.ARM64ReboundMulMemory

namespace Crypto.Ed25519.PublicKey.ARM64.Rebound

open Crypto.Ed25519.PublicKey (basePoint linkedTwiceCoefficient)
open Crypto.Ed25519.PublicKey.RISCV64 (PointOperation)
open Crypto.ARM64.Imported (address_reconstruct caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions writeWords_outside)
open Crypto.Reference.SHA512Block (Word)
open Crypto.Baseline (Region BorrowScope)

private theorem coefficientOffset :
    ∀ i : Fin (pointCallList .addition).length,
    (match (PointOperation.addition.callAt i.val).right with
      | .data _ => true
      | .twiceCoefficient => 2384 + 448 + (callSite .addition i.val - 12) + 8 + 2744 == 5928) = true := by
  decide +kernel

private theorem coefficientAddress (base : Word) (s : Arm64.State)
    (i : Fin (pointCallList .addition).length)
    (here : s.pc = (base + 2384#64 + 448#64) + BitVec.ofNat 64 (callSite .addition i.val - 12))
    (selected : (PointOperation.addition.callAt i.val).right = .twiceCoefficient) :
    rightArgument (PointOperation.addition.callAt i.val) s = base + 5928#64 := by
  have off := coefficientOffset i
  simp only [selected, beq_iff_eq] at off
  rw [rightArgument, selected, here]
  simp only [BitVec.add_assoc]
  have rendered := congrArg (BitVec.ofNat 64) off
  simp only [BitVec.ofNat_add, BitVec.add_assoc] at rendered
  rw [rendered]


attribute [local irreducible] pointFieldPrefix mulPrefix mulAddEntry rootMultiplyEntry

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2600000 in
theorem reboundCoefficients {base : Word} {s expanded : Arm64.State} {seed : Vector UInt8 32}
    {borrow : BorrowScope} (point : PointStart base s expanded seed)
    (finished : ReboundMulFinish base s expanded) (scope : ScopedPermissions borrow s.mem)
    (privateCoefficient : ∀ j : Fin 32, ¬ borrow.exclusive (base + 5928#64 + BitVec.ofNat 64 j.val))
    (loaded : fieldAt s (base + 5928#64) = linkedTwiceCoefficient) :
    ∀ n < 256, CoefficientReads .addition (mulAddEntry (mulPrefix (rootMultiplyEntry expanded) n)) := by
  intro n fits
  let mid := mulPrefix (rootMultiplyEntry expanded) n
  let add := mulAddEntry mid
  let round : Fin 256 := ⟨n, fits⟩
  let run := pointMul_replays (base + 2384#64) (rootMultiplyEntry expanded) finished.placement
  refine ⟨?_⟩
  intro i selected
  have here := ((finished.placement.round round).add.calls i).here
  rw [coefficientAddress base _ i here selected, ← loaded]
  obtain ⟨events, trace⟩ : LinkedPath s (pointFieldPrefix .addition add i.val) :=
    point.path.trans ((run.linkedPrefix n (Nat.le_of_lt fits)).trans
      ((run.round round).linkedAddEntry.trans
        ((run.round round).add.linkedPrefix i.val (Nat.le_of_lt i.isLt))))
  apply fieldAt_agrees
  intro j
  let p := base + 5928#64 + BitVec.ofNat 64 j.val
  exact trace.frame_outside_exclusive scope p (privateCoefficient j)

private theorem shiftedFrame (sp : Word) : sp - 288#64 - 96#64 = sp - 1504#64 + 1120#64 := by
  rw [BitVec.sub_sub, show 288#64 + 96#64 = 384#64 from rfl,
    show 1504#64 = 384#64 + 1120#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]

private theorem shiftedCopy (sp : Word) : sp - 288#64 - 480#64 + 256#64 = sp - 1504#64 + 992#64 := by
  rw [BitVec.sub_sub, show 288#64 + 480#64 = 512#64 + 256#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel,
    show 1504#64 = 512#64 + 992#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]


set_option maxRecDepth 8192 in
set_option maxHeartbeats 2800000 in
theorem reboundBasePoint {base : Word} {s expanded : Arm64.State} {seed : Vector UInt8 32} {borrow : BorrowScope}
    (point : PointStart base s expanded seed) (memory : RootPointMemory base s expanded)
    (scope : ScopedPermissions borrow s.mem)
    (stackValid : (⟨s.sp - 1504#64, 1504⟩ : Region).Valid)
    (privateBase : ∀ j : Fin 128, ¬ borrow.exclusive (base + 6160#64 + BitVec.ofNat 64 j.val))
    (outsideStack : ∀ j : Fin 128, ¬ (⟨s.sp - 1504#64, 1504⟩ : Region).Contains
      (base + 6160#64 + BitVec.ofNat 64 j.val))
    (loaded : (pointAt s (base + 6160#64)).point = basePoint) :
    let ready := mulPointers (rootMultiplyEntry expanded)
    SnapshotSourceSeparate ready .x2 256 ∧ (pointAt ready (ready.readReg64 .x2)).point = basePoint := by
  let entry := rootMultiplyEntry expanded
  let ready := mulPointers entry
  have pointers := mulPointers_geometry entry memory.grants.frame
  have src := pointers.2.1.trans point.basePoint
  have entrySP := point.stack
  have baseGap (j : Fin 128) (start : Word) (offset bytes : Nat) (fits : offset + bytes ≤ 1504)
      (onStack : start = s.sp - 1504#64 + BitVec.ofNat 64 offset) :
      bytes ≤ (base + 6160#64 + BitVec.ofNat 64 j.val - start).toNat := by
    let addr := base + 6160#64 + BitVec.ofNat 64 j.val
    let off := (addr - start).toNat
    change bytes ≤ off
    by_contra! near
    have rebuilt := address_reconstruct start addr
    change start + BitVec.ofNat 64 off = addr at rebuilt
    rw [onStack, BitVec.add_assoc, ← BitVec.ofNat_add] at rebuilt
    apply outsideStack j
    change (⟨s.sp - 1504#64, 1504⟩ : Region).Contains addr
    rw [← rebuilt]
    exact caller_region_contains_offset _ stackValid _ (by change offset + off < 1504; omega)
  have target : ready.readReg64 .x15 = s.sp - 288#64 - 480#64 := pointers.1.trans (congrArg (· - 480#64) entrySP)
  have savedBase : entry.sp - 96#64 = (s.sp - 1504#64) + BitVec.ofNat 64 1120 := by
    rw [entrySP]
    exact shiftedFrame s.sp
  have asStack (i : Fin 4) : snapshotTarget ready 256 i.val =
      (s.sp - 1504#64) + BitVec.ofNat 64 (992 + 32 * i.val) := by
    rw [snapshotTarget, target]
    have addr : BitVec.ofNat 64 (256 + 32 * i.val) = 256#64 + BitVec.ofNat 64 (32 * i.val) := BitVec.ofNat_add _ _
    rw [addr, ← BitVec.add_assoc, shiftedCopy, BitVec.add_assoc, ← show BitVec.ofNat 64 992 = 992#64 from rfl,
      ← BitVec.ofNat_add]
  refine ⟨⟨?_⟩, ?_⟩
  · intro i j
    rw [src]
    exact baseGap j _ _ 32 (by have := i.isLt; omega) (asStack i)
  · obtain ⟨events, trace⟩ := point.path
    have unchanged : pointAt ready (base + 6160#64) = pointAt s (base + 6160#64) := by
      apply pointAt_of_cells
      intro j
      let p := base + 6160#64 + BitVec.ofNat 64 j.val
      have outside := privateBase j
      have saved : ready.mem.cells p = entry.mem.cells p := by
        rw [show ready.mem = _ from pointers.2.2]
        exact writeWords_outside _ _ _ 12 _ (baseGap j _ 1120 96 (by decide) savedBase)
      exact saved.trans (trace.frame_outside_exclusive scope p outside)
    rw [src, unchanged, loaded]


end Crypto.Ed25519.PublicKey.ARM64.Rebound
