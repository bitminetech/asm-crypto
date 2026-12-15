import Proofs.KzgBatchInverse.X86Launch

namespace Crypto.Kzg.BatchInverse.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000



open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.FrInverse (encodeValue)

def turnBound := Crypto.Kzg.FrPow.X86_64.Inverse.stepBound

structure Inverted (c : Context) (i : Nat) (x : Fr) (s u : Cpu) : Prop where
  regs : Cursor c i 220 u
  effect : FieldCall c.frame c.frame.inverse (view s) (view u) x.inverse

namespace Launch

variable {c d : Context} {s t b v : Cpu} {i : Nat} {es : List (Event)} {x : Fr}

def inversion (h : Launch c .invert i s t) (hx : residue (view s) c.frame.product.base = encodeValue x) :=
  Inversion.call h.inverse x ((h.cursor.layout.product.transfer h.local_store).trans hx)

theorem inverted (h : Launch c .invert i s t) (hx : residue (view s) c.frame.product.base = encodeValue x)
    (path : c.Path t es (Inversion.result (h.inversion hx))) :
    Inverted c i x s (Inversion.result (h.inversion hx)) := by
  have g := h.cursor.layout.good.blocks
  have effect := Inversion.writes h.inverse x ((h.cursor.layout.product.transfer h.local_store).trans hx)
  have active := h.active.field path effect g.2.2.2.2.1 g.2.2.2.2.2.2
  exact ⟨h.resume (Inversion.returned (h.inversion hx)) active,h.field effect⟩

private theorem shared {l r : Address} (a : Inversion.Call l) (b : Inversion.Call r) (base : l = r)
    (stack : a.cpu.regs.get .rsp = b.cpu.regs.get .rsp)
    (input : a.cpu.regs.get .rdi = b.cpu.regs.get .rdi)
    (output : a.cpu.regs.get .rsi = b.cpu.regs.get .rsi)
    (link : a.cpu.mem.readSize .q (a.cpu.regs.get .rsp) = b.cpu.mem.readSize .q (b.cpu.regs.get .rsp)) : Inversion.trace a = Inversion.trace b := by
  subst r
  exact Inversion.public_trace a b (Inversion.child_public a b stack input output link)

theorem turn (same : Public c d) (h : Launch c .invert i s t) (j : Launch d .invert i b v)
    (hx : residue (view s) c.frame.product.base = encodeValue x)
    (jx : residue (view b) d.frame.product.base = encodeValue x) :
    ∃ u w, ∃ es : List (Event), c.Path t es u ∧ d.Path v es w ∧ es.length ≤ turnBound ∧
      Inverted c i x s u ∧ Inverted d i x b w := by
  have addr : c.inv = d.inv := by unfold Context.inv;rw [same.base,same.adx]
  let a := h.inversion hx
  let z := j.inversion jx
  have pair := shared a z addr
    (h.stack.trans (by rw [same.stack];exact j.stack.symm))
    (h.inverse.src.trans (by rw [same.stack];exact j.inverse.src.symm))
    (h.inverse.dst.trans (by rw [same.stack];exact j.inverse.dst.symm))
    (h.link_value.trans (by rw [same.base];exact j.link_value.symm))
  have left : c.Path t (Inversion.trace a) (Inversion.result a) := embed_inverse a
  have right : d.Path v (Inversion.trace z) (Inversion.result z) := embed_inverse z
  rw [← pair] at right
  exact ⟨_,_,_,left,right,Inversion.bound a,h.inverted hx left,j.inverted jx right⟩

end Launch
end Crypto.Kzg.BatchInverse.X86_64
