import Proofs.BlsHashToG2.X86Writing

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2.X86_64.Stages

open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point (Input Retained)
open X86
open Crypto.X86_64 (Event DataByte byteView)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.BlsXmd.X86_64 (rd)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child l.dst}
  {base : Address} {a b s t : Cpu} {fast : Bool}


open Crypto.BlsXmd.X86_64 (record)
variable {ra rb : Authority}

open Crypto.BlsHashToG2Point (savedAt)
open EthLib.Cryptography.Bls (G2)
variable {q : G2}

open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
open Crypto.BlsHashToG2Point.X86_64.Stages (byte_retained)
variable [FeatureProfile]
local instance : Crypto.BlsG2Affine.X86_64.FeatureProfile := ⟨hasADX⟩

open Crypto.BlsG2Affine.X86_64.HashCaller (Ready Run)

theorem Cursor.after_affine (x : Cursor l base a q 186 s)
    (p : Entry l msg dst base hasADX ra a) (finite : q.isInfinity = false)
    (fits : l.fits) (e : Entered hasADX base .affine s (entered hasADX .affine s))
    {h : Ready l (a.regs.get .rsp) (affineBase base) ra (entered hasADX .affine s)}
    {trace : List Event} (r : Run h trace t) :
    Writing l base a 0 202 t := by
  have v := x.affine_data p.inputs.room fits e
  have ready := r.packed v.1 v.2 finite
  have keep := (r.effect v.1).2
  have result := r.result
  refine ⟨?_,ready,result.returns.trans e.link,?_⟩

  · exact x.exit.back p e result.live result.stack (packing_view ready) keep
  · exact (result.saved 3).trans (e.point.trans x.output)

inductive AffineHop (l : Layout) (base : Address) (auth : Authority) :
    Cpu → List Event → Cpu → Prop where
  | run {s u t top e f}
      {h : Ready l top (affineBase base) auth u}
      (enter : LinkedReplay (profileWrapperFamily hasADX base) auth s e u) (r : Run h f t) :
      AffineHop l base auth s (e ++ f) t

theorem affine_pair (p : Entry l msg dst base hasADX ra a) (d : Entry l msg dst base hasADX rb b)
    (fits : l.fits) (finite : q.isInfinity = false) (stack : (a.regs.get .rsp) = (b.regs.get .rsp))
    (pa : Push ra a) (pb : Push rb b) (ga : AffineSupply l base ra a) (gb : AffineSupply l base rb b)
    (x : Cursor l base a q (choice q) s) (y : Cursor l base b q (choice q) t) :
    ∃ u v e, List.length e ≤ 6 + BlsG2Affine.X86_64.instructionBound ∧
      AffineHop l base ra s e u ∧ AffineHop l base rb t e v ∧
      Writing l base a 0 202 u ∧ Writing l base b 0 202 v := by
  rw [choice,if_neg (Bool.eq_false_iff.mp finite)] at x y

  have sp : s.regs.get .rsp = t.regs.get .rsp := by rw [x.exit.stack,y.exit.stack,stack]
  have lhs : LinkAccess ra s := by unfold LinkAccess;rw [x.exit.stack];exact pa
  have rhs : LinkAccess rb t := by unfold LinkAccess;rw [y.exit.stack];exact pb
  obtain ⟨e,left,right,len⟩ := invoke_paired .affine x.pc y.pc x.exit.live y.exit.live sp
    (p.image _ x.view) (d.image _ y.view) p.code d.code
    (lhs.invoke .affine x.pc x.exit.live p.code) (rhs.invoke .affine y.pc y.exit.live d.code)

  have a₁ := x.to_affine ga
  have b₁ := y.to_affine gb
  have ha := x.affine_ready p fits ga a₁
  have hb := y.affine_ready d fits gb b₁
  have run : ∃ u v f, List.length f ≤ BlsG2Affine.X86_64.instructionBound ∧
      Run ha f u ∧ Run hb f v := by
    revert hb
    rw [← stack]
    intro hb
    exact BlsG2Affine.X86_64.HashCaller.pair ha hb (a₁.link.trans b₁.link.symm)
  obtain ⟨u,v,f,size,r,z⟩ := run
  exact ⟨u,v,e++f,by rw [List.length_append];exact Nat.add_le_add len size,.run left r,.run right z,
    x.after_affine p finite fits a₁ r,
    y.after_affine d finite fits b₁ z⟩

#print axioms Cursor.after_affine
#print axioms affine_pair

end Crypto.BlsHashToG2.X86_64.Stages
