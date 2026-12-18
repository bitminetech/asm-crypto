import Proofs.BlsHashToG2.X86AffineSetup
import Proofs.BlsHashToG2.Advance
import Proofs.BlsHashToG2Point.X86Push

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsG2Affine.X86_64.HashCaller

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.BlsFp2Inverse.X86_64 (limbs_view)
variable [FeatureProfile]

open Crypto.BlsHashToG2Point (Retained savedAt)
open Crypto.BlsHashToG2 (Packing Hashed Computed coords)
open Crypto.BlsXmd.ARM64 (Same)
open Crypto.HMACSHA256 (stackRegion)
open EthLib.Cryptography.Bls (G2)

variable {l : Crypto.BlsHashToG2.Layout} {top base : BitVec 64} {auth other : Authority}
  {s t : Cpu} {log : List Event} {q : G2} {m : Arm64.Memory}

structure Run (h : Ready l top base auth s) (log : List Event) (t : Cpu) : Prop where
  path : Path s h.invoke.authority s log t
  result : SerialResult h.invoke t

variable {h : Ready l top base auth s}

theorem Run.access (_r : Run h log t) : Retained (byteView s.mem) (byteView t.mem) :=
  Crypto.BlsHashToG2Point.X86_64.Stages.byte_retained _ _

theorem Run.effect (r : Run h log t) (e : Hashed l top 3064 m (byteView s.mem)) :
    Hashed l top 3064 m (byteView t.mem) ∧ Same (byteView s.mem) (byteView t.mem) (stackRegion top 48) := by
  apply h.geometry.affine_effect r.access _ e
  intro p out stk
  rw [← h.output] at out
  rw [← h.frameEq] at stk
  exact congrArg (fun x => some (none,x)) (r.result.frame p stk out)

theorem Run.coords_eq (r : Run h log t) :
    coords (byteView t.mem) (savedAt top 248) = BlsG2Affine.reference (BlsG2Double.readPoint (byteView s.mem) l.temp) := by
  have v : outputValue s t = BlsG2Affine.reference (inputPoint s) := r.result.value
  rw [h.value] at v
  have zero : (Operand.output 0).address (layout s) = savedAt top 248 := by
    change s.regs.get .rsi + 0#64 = _
    rw [BitVec.add_zero,h.second]
  have next : (Operand.output 1).address (layout s) = savedAt top 248 + 96#64 := by
    change s.regs.get .rsi + 96#64 = _
    rw [h.second]
  simp only [outputValue,read,zero,next,limbs_view] at v
  exact v

theorem Run.packed (r : Run h log t) (e : Hashed l top 3064 m (byteView s.mem))
    (v : Computed l (byteView s.mem) q) (finite : q.isInfinity = false) :
    Packing l top 3064 248 0 m (byteView t.mem) :=
  Packing.start v h.geometry.fits finite r.coords_eq (r.effect e).1

theorem pair (a : Ready l top base auth s) (b : Ready l top base other t)
    (same : s.mem.readSize .q (s.regs.get .rsp) = t.mem.readSize .q (t.regs.get .rsp)) :
    ∃ u v e, List.length e ≤ instructionBound ∧ Run a e u ∧ Run b e v := by
  have first := a.first.trans b.first.symm
  have second := a.second.trans b.second.symm
  have stack := a.stack.trans b.stack.symm
  obtain ⟨u,v,e,len,p,r,i,j⟩ := paired a.invoke b.invoke ⟨first,second,stack,same⟩
  exact ⟨u,v,e,len,⟨p,i⟩,⟨r,j⟩⟩

#print axioms Run.access
#print axioms Run.effect
#print axioms Run.coords_eq
#print axioms Run.packed
#print axioms pair

end Crypto.BlsG2Affine.X86_64.HashCaller
