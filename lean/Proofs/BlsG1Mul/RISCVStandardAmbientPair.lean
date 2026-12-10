import Proofs.BlsG1Mul.RISCVStandardAmbientResources
import Proofs.BlsG1Mul.RISCVStandardAmbientReplay

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU Access memoryEvent)
open Crypto.Baseline (CallAccess)
open Crypto.RISCV64.Linked (Replay)
open Crypto.BlsG1Double (coordinates pointValue pointRegion onCurve)
open Crypto.BlsG1Double.RISCV64 (ReturnFacts)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem view_pc view_register default_view_read_words restricted_read64)
open EthLib.Cryptography.Bls (Fp G1)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

private theorem ambient_point_view (s : CPU) (sc : Crypto.Baseline.BorrowScope) (p : BitVec 64) :
    pointValue (view sc s).mem p = pointValue s.mem p := by
  unfold pointValue Crypto.BlsFp2Mul.fieldValue
  simp only [view_mem, default_view_read_words]

private theorem limbs_view (s : CPU) (sc : Crypto.Baseline.BorrowScope) (p : BitVec 64) :
    readLimbs (view sc s).mem p = readLimbs s.mem p := by
  simp only [readLimbs, view_mem, restricted_read64]

theorem ambient_entry_return_pair (a b : CPU) {p q : G1 Fp}
    (ra : EntryResources a) (rb : EntryResources b)
    (pa : pointValue a.mem (a.reg 10#5) = coordinates p)
    (pb : pointValue b.mem (b.reg 10#5) = coordinates q)
    (curveA : onCurve p) (curveB : onCurve q)
    (samePC : a.pc = b.pc) (sameSP : a.reg 2#5 = b.reg 2#5)
    (sameResult : a.reg 12#5 = b.reg 12#5) (sameScalar : a.reg 11#5 = b.reg 11#5)
    (samePoint : a.reg 10#5 = b.reg 10#5) :
    ∃ x y events, Replay (imagesAt a) a events x ∧ Replay (imagesAt a) b events y ∧
      (∀ e ∈ events, ∀ t ∈ e, CallAccess (scopeAt a) (memoryEvent t)) ∧
      (∀ e ∈ events, ∀ t ∈ e, CallAccess (scopeAt b) (memoryEvent t)) ∧
      ReturnFacts a x ∧ ReturnFacts b y ∧ x.reg 10#5 = 0#64 ∧ y.reg 10#5 = 0#64 ∧
      pointValue x.mem (a.reg 12#5) = coordinates (Crypto.BlsG1Mul.reference (readLimbs a.mem (a.reg 11#5)).value p) ∧
      pointValue y.mem (b.reg 12#5) = coordinates (Crypto.BlsG1Mul.reference (readLimbs b.mem (b.reg 11#5)).value q) ∧
      G1.projectiveEq (Crypto.BlsG1Mul.reference (readLimbs a.mem (a.reg 11#5)).value p)
        (G1.mulNat p (readLimbs a.mem (a.reg 11#5)).value) = true ∧
      G1.projectiveEq (Crypto.BlsG1Mul.reference (readLimbs b.mem (b.reg 11#5)).value q)
        (G1.mulNat q (readLimbs b.mem (b.reg 11#5)).value) = true ∧
      (∀ addr, ¬(entryStack a).Contains addr → ¬(pointRegion (a.reg 12#5)).Contains addr → x.mem.cells addr = a.mem.cells addr) ∧
      (∀ addr, ¬(entryStack b).Contains addr → ¬(pointRegion (b.reg 12#5)).Contains addr → y.mem.cells addr = b.mem.cells addr) ∧
      events.length = traceCount := by
  have qa : pointValue (view (scopeAt a) a).mem ((view (scopeAt a) a).reg 10#5) = coordinates p := by
    simpa only [view_register, ambient_point_view] using pa
  have qb : pointValue (view (scopeAt b) b).mem ((view (scopeAt b) b).reg 10#5) = coordinates q := by
    simpa only [view_register, ambient_point_view] using pb
  obtain ⟨x,y,events,px,py,fx,fy,zx,zy,vx,vy,ex,ey,_,_,len⟩ :=
    entry_return_pair (view (scopeAt a) a) (view (scopeAt b) b)
      (clipped_resources a ra) (clipped_resources b rb) qa qb curveA curveB
      (by simpa only [view_pc] using samePC)
      (by simpa only [view_register] using sameSP)
      (by simpa only [view_register] using sameResult)
      (by simpa only [view_register] using sameScalar)
      (by simpa only [view_register] using samePoint)
  have rightsX := px.borrowed_accesses (Crypto.BlsFp6Mul.RISCV64.restricted_scope (scopeAt a) a.mem)
  have rightsY := py.borrowed_accesses (Crypto.BlsFp6Mul.RISCV64.restricted_scope (scopeAt b) b.mem)
  obtain ⟨actualX, pathX, sameX, frameX⟩ := restore_replay px a rfl
  obtain ⟨actualY, pathY, sameY, frameY⟩ := restore_replay py b rfl
  rw [sameX] at fx zx vx
  rw [sameY] at fy zy vy
  refine ⟨actualX,actualY,events,?_,?_,rightsX,rightsY,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,len⟩
  · simpa only [imagesAt, view_pc] using pathX
  · simpa only [imagesAt, view_pc] using pathY
  · exact ⟨by simpa only [view_pc, view_register] using fx.pc,
      by simpa only [view_register] using fx.sp,
      fun i => by simpa only [view_register] using fx.saved i⟩
  · exact ⟨by simpa only [view_pc, view_register] using fy.pc,
      by simpa only [view_register] using fy.sp,
      fun i => by simpa only [view_register] using fy.saved i⟩
  · simpa only [view_register] using zx
  · simpa only [view_register] using zy
  · simpa only [view_register, ambient_point_view, limbs_view] using vx
  · simpa only [view_register, ambient_point_view, limbs_view] using vy
  · simpa only [view_register, limbs_view] using ex
  · simpa only [view_register, limbs_view] using ey
  · intro addr awayStack awayOutput
    exact frameX addr (by simpa [scopeAt] using And.intro awayOutput awayStack)
  · intro addr awayStack awayOutput
    exact frameY addr (by simpa [scopeAt] using And.intro awayOutput awayStack)

#print axioms ambient_entry_return_pair
end Crypto.BlsG1Mul.Standard.RISCV64
