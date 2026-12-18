import Proofs.BlsHashToG2.ARMWriting

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2.ARM64.Stages

open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point (Input Retained)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child l.dst}
  {base : Address} {a b s t : Arm64.State} {fast : Bool}


open Crypto.BlsHashToG2Point (savedAt)
open EthLib.Cryptography.Bls (G2)
variable {q : G2}

open Crypto.BlsG2Affine.ARM64.HashCaller (Ready Run)

theorem Cursor.after_affine (x : Cursor l base fast a q 192 s)
    (p : Entry l msg dst base a) (finite : q.isInfinity = false)
    (e : Entered .affine base s (entered .affine s))
    {h : Ready l a.sp (affineBase base) (entered .affine s)}
    {trace : List InstructionObservation} (r : Run h trace t) :
    Writing l base fast a 0 204 t := by
  have v := x.affine_data e
  have ready := r.packed v.1 v.2 finite
  have keep := (r.effect v.1).2
  have result := r.result
  refine ⟨?_,ready,result.returns.trans e.link,?_⟩

  · exact x.exit.back p e result.live result.abi (packing_view ready) keep
  · exact (congrFun result.abi.nonvolatile 4).trans (e.point.trans x.output)

inductive AffineHop (l : Layout) (base : Address) :
    Arm64.State → List InstructionObservation → Arm64.State → Prop where
  | run {s u t top e f}
      {h : Ready l top (affineBase base) u}
      (enter : LinkedExecution (imageAt base) s e u) (r : Run h f t) :
      AffineHop l base s (e ++ f) t

theorem affine_pair (p : Entry l msg dst base a) (d : Entry l msg dst base b)
    (fits : l.fits) (finite : q.isInfinity = false) (stack : a.sp = b.sp)
    (ga : AffineSupply l base a) (gb : AffineSupply l base b)
    (x : Cursor l base fast a q (choice q) s) (y : Cursor l base fast b q (choice q) t) :
    ∃ u v e, List.length e ≤ 6 + BlsG2Affine.ARM64.instructionBound ∧
      AffineHop l base s e u ∧ AffineHop l base t e v ∧
      Writing l base fast a 0 204 u ∧ Writing l base fast b 0 204 v := by
  rw [choice,if_neg (Bool.eq_false_iff.mp finite)] at x y

  have sp : s.sp = t.sp := by rw [x.exit.stack,y.exit.stack,stack]
  obtain ⟨e,len,left,right⟩ := invoke_paired .affine x.pc y.pc x.exit.live y.exit.live sp
    (p.image _ x.view) (d.image _ y.view)

  have a₁ := x.to_affine
  have b₁ := y.to_affine
  have ha := x.affine_ready p fits ga a₁
  have hb := y.affine_ready d fits gb b₁
  have run : ∃ u v f, List.length f ≤ BlsG2Affine.ARM64.instructionBound ∧
      Run ha f u ∧ Run hb f v := by
    revert hb
    rw [← stack]
    intro hb
    exact BlsG2Affine.ARM64.HashCaller.pair ha hb (a₁.link.trans b₁.link.symm)
  obtain ⟨u,v,f,size,r,z⟩ := run
  exact ⟨u,v,e++f,by rw [List.length_append];exact Nat.add_le_add len size,.run left r,.run right z,
    x.after_affine p finite a₁ r,
    y.after_affine d finite b₁ z⟩

#print axioms Cursor.after_affine
#print axioms affine_pair

end Crypto.BlsHashToG2.ARM64.Stages
