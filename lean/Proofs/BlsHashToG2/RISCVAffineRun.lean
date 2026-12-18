import Proofs.BlsHashToG2.RISCVAffineSetup
import Proofs.BlsHashToG2.Advance
import Proofs.BlsHashToG2Point.RISCVRetain

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsG2Affine.RISCV64.HashCaller

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.BlsHashToG2Point.RISCV64.Stages (quadratic_stable)
open Crypto.BlsG2Uncompress.RISCV64 (Stable linked_stable)

theorem affine_stable {base : Addr} {c : Invocation base} {s t : CPU} {e : List (List Access)}
    (run : Native c s e t) : Stable s t := by
  induction run with
  | nil => exact .refl _
  | segment _ _ p => exact linked_stable p
  | inverse _ _ _ _ p => exact quadratic_stable p
  | append _ _ x y => exact x.trans y

open Crypto.BlsHashToG2Point (Retained savedAt)
open Crypto.BlsHashToG2 (Packing Hashed Computed coords)
open Crypto.BlsXmd.ARM64 (Same)
open Crypto.HMACSHA256 (stackRegion)
open EthLib.Cryptography.Bls (G2)

variable {l : Crypto.BlsHashToG2.Layout} {top base : BitVec 64} {ambient : BorrowScope}
  {s t : CPU} {log : List (List Access)} {q : G2} {m : Arm64.Memory}

structure Run (h : Ready l top base ambient s) (log : List (List Access)) (t : CPU) : Prop where
  path : Native h.invoke s log t
  result : SerialResult h.invoke t

variable {h : Ready l top base ambient s}

theorem Run.access (r : Run h log t) : Retained s.mem t.mem :=
  ⟨(affine_stable r.path).permissions,(affine_stable r.path).keeps_read⟩

theorem Run.effect (r : Run h log t) (e : Hashed l top 3392 m s.mem) :
    Hashed l top 3392 m t.mem ∧ Same s.mem t.mem (stackRegion top 112) := by
  apply h.geometry.affine_effect r.access _ e
  intro p out stk
  rw [← h.output] at out
  rw [← h.frameEq] at stk
  exact r.result.frame p stk out

theorem Run.coords_eq (r : Run h log t) :
    coords t.mem (savedAt top 304) = BlsG2Affine.reference (BlsG2Double.readPoint s.mem l.temp) := by
  have v : outputValue s t = BlsG2Affine.reference (inputPoint s) := r.result.value
  rw [h.value] at v
  have zero : (Operand.output 0).address (layout s) = savedAt top 304 := by
    change s.reg 11 + 0#64 = _
    rw [BitVec.add_zero,h.second]
  have next : (Operand.output 1).address (layout s) = savedAt top 304 + 96#64 := by
    change s.reg 11 + 96#64 = _
    rw [h.second]
  simp only [outputValue,read,zero,next] at v
  exact v

theorem Run.packed (r : Run h log t) (e : Hashed l top 3392 m s.mem)
    (v : Computed l s.mem q) (finite : q.isInfinity = false) :
    Packing l top 3392 304 0 m t.mem :=
  Packing.start v h.geometry.fits finite r.coords_eq (r.effect e).1

theorem pair (a : Ready l top base ambient s) (b : Ready l top base ambient t)
    (same : s.reg 1 = t.reg 1) :
    ∃ u v e, List.length e ≤ instructionBound ∧ Run a e u ∧ Run b e v := by
  have first := a.first.trans b.first.symm
  have second := a.second.trans b.second.symm
  have stack := a.stack.trans b.stack.symm
  obtain ⟨u,v,e,len,p,r,i,j⟩ := paired a.invoke b.invoke ⟨first,second,stack,same⟩
  exact ⟨u,v,e,len,⟨p,i⟩,⟨r,j⟩⟩

#print axioms affine_stable
#print axioms Run.access
#print axioms Run.effect
#print axioms Run.coords_eq
#print axioms Run.packed
#print axioms pair

end Crypto.BlsG2Affine.RISCV64.HashCaller
