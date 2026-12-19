import Proofs.BlsHashToG2.ARMEncEntry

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
open Crypto.BlsFpToBytes.ARM64.StandardCall.HashCaller (Ready Run Install clip)

variable {i : Fin 4}

theorem Writing.after_field (w : Writing l base fast a i.val (encoder i).start s)
    (p : Entry l msg dst base a) (e : Entered (encoder i) base s (entered (encoder i) s))
    {h : Ready l a.sp (encodedBase base) i (entered (encoder i) s)}
    {trace : List InstructionObservation} (r : Run h trace t) :
    Writing l base fast a (i.val+1) (encReturn i) t := by
  have prior : Packing l a.sp 3296 288 i.val a.mem (entered (encoder i) s).mem := by
    rw [e.memory];exact w.packed
  obtain ⟨data,keep⟩ := r.advance prior

  exact ⟨w.exit.back p e r.live r.abi (packing_view data) (keep.sub (fun _ hit =>
    (p.inputs.room.narrow (by decide : 288 ≤ 3296)).sub (by decide) hit)),data,r.pc.trans e.link,
    (congrFun r.abi.nonvolatile 4).trans (e.point.trans w.output)⟩

inductive FieldHop (l : Layout) (base : Address) (i : Fin 4) :
    Arm64.State → List InstructionObservation → Arm64.State → Prop where
  | run {s u t top e f}
      {h : Ready l top (encodedBase base) i u}
      (enter : LinkedExecution (imageAt base) s e u) (r : Run h f t) :
      FieldHop l base i s (e ++ f) t

def fieldBound := 6 + 520

theorem field_pair (i : Fin 4) (p : Entry l msg dst base a) (d : Entry l msg dst base b)
    (stack : a.sp = b.sp)
    (ga : EncSupply l base a) (gb : EncSupply l base b)
    (x : Writing l base fast a i.val (encoder i).start s) (y : Writing l base fast b i.val (encoder i).start t) :
    ∃ u v e, List.length e ≤ fieldBound ∧
      FieldHop l base i s e u ∧ FieldHop l base i t e v ∧
      Writing l base fast a (i.val+1) (encReturn i) u ∧ Writing l base fast b (i.val+1) (encReturn i) v := by

  have sp : s.sp = t.sp := by rw [x.exit.stack,y.exit.stack,stack]
  obtain ⟨e,len,left,right⟩ := invoke_paired (encoder i) x.pc y.pc x.exit.live y.exit.live sp
    (p.image _ x.view) (d.image _ y.view)

  have a₁ := entered_effect (encoder i) base s x.pc
  have b₁ := entered_effect (encoder i) base t y.pc
  have ha := x.ready p ga a₁
  have hb := y.ready d gb b₁
  have run : ∃ u v f, List.length f ≤ 520 ∧
      Run ha f u ∧
      Run hb f v := by
    revert hb
    rw [← stack]
    intro hb
    exact BlsFpToBytes.ARM64.StandardCall.HashCaller.pair ha hb (a₁.link.trans b₁.link.symm)
  obtain ⟨u,v,f,size,r,z⟩ := run
  exact ⟨u,v,e++f,by rw [List.length_append];exact Nat.add_le_add len size,.run left r,.run right z,
    x.after_field p a₁ r,y.after_field d b₁ z⟩

#print axioms Writing.after_field
#print axioms field_pair

end Crypto.BlsHashToG2.ARM64.Stages
