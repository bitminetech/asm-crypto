import Proofs.BlsHashToG2.RISCVEncEntry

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
open Crypto.BlsFpToBytes.RISCV64.StandardCall.HashCaller (Ready Run Install clip)

variable {i : Fin 4}

theorem Writing.after_field (w : Writing l base a i.val (encoder i).start s)
    (p : Entry l msg dst base a) (e : Entered (encoder i) base s (entered (encoder i) base s))
    {h : Ready l (a.reg 2) (encodedBase base) i (entered (encoder i) base s)}
    {trace : List (List Access)} (r : Run h trace t) :
    Writing l base a (i.val+1) (encReturn i) t := by
  have prior : Packing l (a.reg 2) 3392 304 i.val a.mem (entered (encoder i) base s).mem := by
    rw [e.memory];exact w.packed
  obtain ⟨data,keep⟩ := r.advance prior

  exact ⟨w.exit.back e r.stack r.gp r.tp (keep.sub (fun _ hit =>
    (p.inputs.room.narrow (by decide : 304 ≤ 3392)).sub (by decide) hit)),data,r.pc.trans e.link,r.output.trans (e.point.trans w.output)⟩

inductive FieldHop (l : Layout) (base : Address) (i : Fin 4) :
    CPU → List (List Access) → CPU → Prop where
  | run {s u t top e f}
      {h : Ready l top (encodedBase base) i u}
      (enter : Replay base s e u) (r : Run h f t) :
      FieldHop l base i s (e ++ f) t

def fieldBound := 6 + BlsFpToBytes.RISCV64.StandardCall.stepBound

theorem field_pair (i : Fin 4) (p : Entry l msg dst base a) (d : Entry l msg dst base b)
    (stack : (a.reg 2) = (b.reg 2))
    (ga : EncSupply l base a) (gb : EncSupply l base b)
    (x : Writing l base a i.val (encoder i).start s) (y : Writing l base b i.val (encoder i).start t) :
    ∃ u v e, List.length e ≤ fieldBound ∧
      FieldHop l base i s e u ∧ FieldHop l base i t e v ∧
      Writing l base a (i.val+1) (encReturn i) u ∧ Writing l base b (i.val+1) (encReturn i) v := by

  obtain ⟨e,len,left,right⟩ := invoke_paired (encoder i) s t x.pc y.pc
    (p.image _ x.view) (d.image _ y.view) (p.code _ x.view) (d.code _ y.view)

  have a₁ := entered_effect (encoder i) base s
  have b₁ := entered_effect (encoder i) base t
  have ha := x.ready p ga a₁
  have hb := y.ready d gb b₁
  have run : ∃ u v f, List.length f ≤ BlsFpToBytes.RISCV64.StandardCall.stepBound ∧
      Run ha f u ∧
      Run hb f v := by
    revert hb
    rw [← stack]
    intro hb
    exact BlsFpToBytes.RISCV64.StandardCall.HashCaller.pair ha hb (a₁.link.trans b₁.link.symm)
  obtain ⟨u,v,f,size,r,z⟩ := run
  exact ⟨u,v,e++f,by rw [List.length_append];exact Nat.add_le_add len size,.run left r,.run right z,
    x.after_field p a₁ r,y.after_field d b₁ z⟩

#print axioms Writing.after_field
#print axioms field_pair

end Crypto.BlsHashToG2.RISCV64.Stages
