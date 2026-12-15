import Proofs.KzgBatchInverse.ARMLaunch

namespace Crypto.Kzg.BatchInverse.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000



open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.FrInverse (encodeValue)

def turnBound := Crypto.Kzg.FrInverse.Qualified.ARM64.stepBound

structure Inverted (c : Context) (i : Nat) (x : Fr) (s u : State) : Prop where
  regs : Cursor c i 200 u
  effect : FieldCall c.frame c.frame.inverse (view s) (view u) x.inverse

namespace Launch
attribute [local irreducible] Crypto.Kzg.FrPow.ARM64.powerResult

variable {c d : Context} {s t b v : State} {i : Nat} {es : List (InstructionObservation)} {x : Fr}

abbrev inversion (h : Launch c .invert i s t) (hx : residue (view s) c.frame.product.base = encodeValue x) :=
  Inversion.call h.inverse x ((h.cursor.layout.product.transfer h.local_store).trans hx)

private theorem deliver {u : State} (h : Launch c .invert i s t)
    (path : c.Path t es u) (ret : ChildReturn t u)
    (effect : FieldCall c.frame c.frame.inverse t.mem u.mem x.inverse) :
    Inverted c i x s u := by
  have g := h.cursor.layout.good.blocks
  have a := h.active.field path effect g.2.2.2.2.1 g.2.2.2.2.2.2
  exact ⟨h.resume ret a,h.field effect⟩

theorem inverted (h : Launch c .invert i s t) (hx : residue (view s) c.frame.product.base = encodeValue x)
    (path : c.Path t es (Inversion.result (h.inversion hx))) :
    Inverted c i x s (Inversion.result (h.inversion hx)) :=
  deliver (u := Inversion.result (h.inversion hx)) (x := x) h path (Inversion.returned (h.inversion hx))
    (Inversion.writes h.inverse x ((h.cursor.layout.product.transfer h.local_store).trans hx))

private theorem shared {l r : Address} (a : Inversion.Call l) (b : Inversion.Call r)
    (base : l = r) (stack : a.cpu.sp = b.cpu.sp)
    (input : a.cpu.readReg64 .x0 = b.cpu.readReg64 .x0)
    (output : a.cpu.readReg64 .x1 = b.cpu.readReg64 .x1)
    (link : a.cpu.readReg64 .lr = b.cpu.readReg64 .lr) :
    ∃ es : List InstructionObservation, es.length ≤ turnBound ∧
      LinkedExecution (Crypto.Kzg.FrInverse.Qualified.ARM64.imageAt l) a.cpu es (Inversion.result a) ∧
      LinkedExecution (Crypto.Kzg.FrInverse.Qualified.ARM64.imageAt r) b.cpu es (Inversion.result b) := by
  subst r
  exact Crypto.Kzg.FrInverse.Qualified.ARM64.Serial.paired a b stack input output link

theorem turn (same : Public c d) (h : Launch c .invert i s t) (j : Launch d .invert i b v)
    (hx : residue (view s) c.frame.product.base = encodeValue x)
    (jx : residue (view b) d.frame.product.base = encodeValue x) :
    ∃ u w, ∃ es : List (InstructionObservation), c.Path t es u ∧ d.Path v es w ∧ es.length ≤ turnBound ∧
      Inverted c i x s u ∧ Inverted d i x b w := by
  have addr : c.inv = d.inv := by unfold Context.inv;rw [same.base]
  let a := h.inversion hx
  let z := j.inversion jx
  have pair := shared a z addr
    (h.stack.trans (by rw [same.stack];exact j.stack.symm))
    (h.inverse.src.trans (by rw [same.stack];exact j.inverse.src.symm))
    (h.inverse.dst.trans (by rw [same.stack];exact j.inverse.dst.symm))
    (h.link_value.trans (by rw [same.base];exact j.link_value.symm))
  obtain ⟨es,bound,p,q⟩ := pair
  have left : c.Path t es (Inversion.result a) := embed_inverse p
  have right : d.Path v es (Inversion.result z) := embed_inverse q
  exact ⟨_,_,_,left,right,bound,h.inverted hx left,j.inverted jx right⟩

end Launch
end Crypto.Kzg.BatchInverse.ARM64
