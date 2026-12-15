import Proofs.KzgBatchInverse.RISCVLaunch

namespace Crypto.Kzg.BatchInverse.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000



open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.FrInverse (encodeValue)

def turnBound := Crypto.Kzg.FrPow.RISCV64.Inverse.stepBound

structure Inverted (c : Context) (i : Nat) (x : Fr) (s u : CPU) : Prop where
  regs : Cursor c i 182 u
  effect : FieldCall c.frame c.frame.inverse (view s) (view u) x.inverse

namespace Launch
attribute [local irreducible] Crypto.Kzg.FrPow.RISCV64.serial

variable {c d : Context} {s t b v : CPU} {i : Nat} {es : List (List Access)} {x : Fr}

abbrev inversion (h : Launch c .invert i s t) (hx : residue (view s) c.frame.product.base = encodeValue x) :=
  Inversion.call h.inverse x ((h.cursor.layout.product.transfer h.local_store).trans hx)

private theorem deliver {u : CPU} (h : Launch c .invert i s t)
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

private theorem shared {l r : Address} (a : Inversion.Call l) (b : Inversion.Call r) (base : l = r)
    (stack : a.cpu.reg 2#5 = b.cpu.reg 2#5)
    (input : a.cpu.reg 10#5 = b.cpu.reg 10#5)
    (output : a.cpu.reg 11#5 = b.cpu.reg 11#5)
    (link : a.cpu.reg 1#5 = b.cpu.reg 1#5) : Inversion.trace a = Inversion.trace b := by
  subst r
  exact Inversion.public_trace a b (Inversion.child_public a b stack input output link)

theorem turn (same : Public c d) (h : Launch c .invert i s t) (j : Launch d .invert i b v)
    (hx : residue (view s) c.frame.product.base = encodeValue x)
    (jx : residue (view b) d.frame.product.base = encodeValue x) :
    ∃ u w, ∃ es : List (List Access), c.Path t es u ∧ d.Path v es w ∧ es.length ≤ turnBound ∧
      Inverted c i x s u ∧ Inverted d i x b w := by
  have addr : c.inv = d.inv := by unfold Context.inv;rw [same.base]
  let a := h.inversion hx
  let z := j.inversion jx
  have pair := shared a z addr
    (h.stack.trans (by rw [same.stack];exact j.stack.symm))
    (h.inverse.src.trans (by rw [same.stack];exact j.inverse.src.symm))
    (h.inverse.dst.trans (by rw [same.stack];exact j.inverse.dst.symm))
    (h.link_value.trans (by rw [same.base];exact j.link_value.symm))
  have left : c.Path t (Inversion.trace a) (Inversion.result a) := embed_inverse a h.ready.code h.ready.invExec
  have right : d.Path v (Inversion.trace z) (Inversion.result z) := embed_inverse z j.ready.code j.ready.invExec
  rw [← pair] at right
  exact ⟨_,_,_,left,right,Inversion.bound a,h.inverted hx left,j.inverted jx right⟩

end Launch
end Crypto.Kzg.BatchInverse.RISCV64
