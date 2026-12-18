import Proofs.BlsHashToG2.RISCVWriting

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2.RISCV64.Stages

open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.RISCV64 (CPU Access)
open Crypto.Poly1305.RISCV64 (CodeGrants savedOffset reservedStack)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child l.dst}
  {base : Address} {a b s t : CPU} {fast : Bool}


open Crypto.BlsHashToG2Point (savedAt)
open EthLib.Cryptography.Bls (G2)
variable {q : G2}
variable {sc : BorrowScope}

open Crypto.BlsG2Affine.RISCV64.HashCaller (Ready Run)

theorem Cursor.after_affine (x : Cursor l base a q 106 s)
    (finite : q.isInfinity = false)
    (e : Entered .affine base s (entered .affine base s))
    {h : Ready l (a.reg 2) (affineBase base) sc (entered .affine base s)}
    {trace : List (List Access)} (r : Run h trace t) :
    Writing l base a 0 116 t := by
  have v := x.affine_data e
  have ready := r.packed v.1 v.2 finite
  have keep := (r.effect v.1).2
  have result := r.result
  refine ⟨?_,ready,result.returns.trans e.link,?_⟩

  · exact x.exit.back e result.stack (result.regs 3 (by decide)) (result.regs 4 (by decide)) keep
  · exact (result.regs 20 (by decide)).trans (e.point.trans x.output)

inductive AffineHop (l : Layout) (base : Address) (sc : BorrowScope) :
    CPU → List (List Access) → CPU → Prop where
  | run {s u t top e f}
      {h : Ready l top (affineBase base) sc u}
      (enter : Replay base s e u) (r : Run h f t) :
      AffineHop l base sc s (e ++ f) t

theorem affine_pair (p : Entry l msg dst base a) (d : Entry l msg dst base b)
    (fits : l.fits) (finite : q.isInfinity = false) (stack : (a.reg 2) = (b.reg 2))
    (ga : AffineSupply l base sc a) (gb : AffineSupply l base sc b)
    (x : Cursor l base a q (choice q) s) (y : Cursor l base b q (choice q) t) :
    ∃ u v e, List.length e ≤ 6 + BlsG2Affine.RISCV64.instructionBound ∧
      AffineHop l base sc s e u ∧ AffineHop l base sc t e v ∧
      Writing l base a 0 116 u ∧ Writing l base b 0 116 v := by
  rw [choice,if_neg (Bool.eq_false_iff.mp finite)] at x y

  obtain ⟨e,len,left,right⟩ := invoke_paired .affine s t x.pc y.pc
    (p.image _ x.view) (d.image _ y.view) (p.code _ x.view) (d.code _ y.view)

  have a₁ := to_affine (base := base) (s := s)
  have b₁ := to_affine (base := base) (s := t)
  have ha := x.affine_ready p fits ga a₁
  have hb := y.affine_ready d fits gb b₁
  have run : ∃ u v f, List.length f ≤ BlsG2Affine.RISCV64.instructionBound ∧
      Run ha f u ∧ Run hb f v := by
    revert hb
    rw [← stack]
    intro hb
    exact BlsG2Affine.RISCV64.HashCaller.pair ha hb (a₁.link.trans b₁.link.symm)
  obtain ⟨u,v,f,size,r,z⟩ := run
  exact ⟨u,v,e++f,by rw [List.length_append];exact Nat.add_le_add len size,.run left r,.run right z,
    x.after_affine finite a₁ r,
    y.after_affine finite b₁ z⟩

#print axioms Cursor.after_affine
#print axioms affine_pair

end Crypto.BlsHashToG2.RISCV64.Stages
