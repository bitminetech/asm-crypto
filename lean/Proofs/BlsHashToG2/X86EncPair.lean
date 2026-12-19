import Proofs.BlsHashToG2.X86EncEntry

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

open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
open Crypto.BlsHashToG2Point.X86_64.Stages (byte_retained)
variable [FeatureProfile]

variable {i : Fin 4}

theorem Writing.after_field (w : Writing l base a i.val (encoder i).start s)
    (p : Entry l msg dst base hasADX ra a) (e : Entered hasADX base (encoder i) s (entered hasADX (encoder i) s))
    {trace : List Event} (r : EncoderRun l (a.regs.get .rsp) (encodedBase base) ra i (entered hasADX (encoder i) s) hasADX trace t) :
    Writing l base a (i.val+1) (encReturn i) t := by

  obtain ⟨data,keep,live,stack,out,pc⟩ := r.back (w.push p.inputs.room e)
  exact ⟨w.exit.back p e live stack (packing_view data) (keep.sub (fun _ hit =>
    (p.inputs.room.narrow (by decide : 248 ≤ 3064)).sub (by decide) hit)),data,pc.trans e.link,
    out.trans (e.point.trans w.output)⟩

inductive FieldHop (l : Layout) (base : Address) (auth : Authority) (i : Fin 4) :
    Cpu → List Event → Cpu → Prop where
  | run {s u t top e f}
      (enter : LinkedReplay (profileWrapperFamily hasADX base) auth s e u) (r : EncoderRun l top (encodedBase base) auth i u hasADX f t) :
      FieldHop l base auth i s (e ++ f) t

def fieldBound := 6 + encBound

theorem field_pair (i : Fin 4) (p : Entry l msg dst base hasADX ra a) (d : Entry l msg dst base hasADX rb b)
    (stack : (a.regs.get .rsp) = (b.regs.get .rsp))
    (pa : Push ra a) (pb : Push rb b) (ga : EncSupply l base ra a) (gb : EncSupply l base rb b)
    (x : Writing l base a i.val (encoder i).start s) (y : Writing l base b i.val (encoder i).start t) :
    ∃ u v e, List.length e ≤ fieldBound ∧
      FieldHop l base ra i s e u ∧ FieldHop l base rb i t e v ∧
      Writing l base a (i.val+1) (encReturn i) u ∧ Writing l base b (i.val+1) (encReturn i) v := by

  have sp : s.regs.get .rsp = t.regs.get .rsp := by rw [x.exit.stack,y.exit.stack,stack]
  have lhs : LinkAccess ra s := by unfold LinkAccess;rw [x.exit.stack];exact pa
  have rhs : LinkAccess rb t := by unfold LinkAccess;rw [y.exit.stack];exact pb
  obtain ⟨e,left,right,len⟩ := invoke_paired (encoder i) x.pc y.pc x.exit.live y.exit.live sp
    (p.image _ x.view) (d.image _ y.view) p.code d.code
    (lhs.invoke (encoder i) x.pc x.exit.live p.code) (rhs.invoke (encoder i) y.pc y.exit.live d.code)


  have target : canonical ((encoder i).target hasADX base) = true := by
    fin_cases i <;> exact ga.target
  have a₁ : Entered hasADX base (encoder i) s (entered hasADX (encoder i) s) :=
    entered_effect (encoder i) x.pc x.exit.live target
  have b₁ : Entered hasADX base (encoder i) t (entered hasADX (encoder i) t) :=
    entered_effect (encoder i) y.pc y.exit.live target
  have ha := x.ready p ga a₁
  have hb := y.ready d gb b₁
  have run : ∃ u v f, List.length f ≤ encBound ∧
      EncoderRun l (a.regs.get .rsp) (encodedBase base) ra i (entered hasADX (encoder i) s) hasADX f u ∧
      EncoderRun l (b.regs.get .rsp) (encodedBase base) rb i (entered hasADX (encoder i) t) hasADX f v := by
    revert hb
    rw [← stack]
    intro hb
    exact encoder_pair ha hb (a₁.link.trans b₁.link.symm)
  obtain ⟨u,v,f,size,r,z⟩ := run
  exact ⟨u,v,e++f,by rw [List.length_append];exact Nat.add_le_add len size,.run left r,.run right z,
    x.after_field p a₁ r,y.after_field d b₁ z⟩

#print axioms Writing.after_field
#print axioms field_pair

end Crypto.BlsHashToG2.X86_64.Stages
