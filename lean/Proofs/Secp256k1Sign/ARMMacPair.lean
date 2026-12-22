import Proofs.Secp256k1Sign.ARMMacInvoke
import Proofs.HMACSHA256.ARM64EntryProfileTrace

namespace Crypto.Secp256k1.Sign.ARM64
open Crypto.HMACSHA256.ARM64
open Crypto.ARM64.CallFrame (State)

set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

theorem mac_child_public {fast os base sp tp a b xs ys scope scope' u v} {s t : State} {c d : Mac}
    (g : MacResources fast os base sp s.cpu a) (h : MacResources fast os base tp t.cpu b)
    (stack : sp = tp) (sz : shape c = shape d)
    (link : s.cpu.readReg64 .lr = t.cpu.readReg64 .lr)
    (left : ProfileEntrySerial fast os base s c.key c.message 56 200 a scope xs u)
    (right : ProfileEntrySerial fast os base t d.key d.message 56 200 b scope' ys v) : xs = ys := by
  subst tp
  have keys : c.k.size = d.k.size := congrArg Prod.fst sz
  have msgs : c.m.size = d.m.size := congrArg Prod.snd sz
  exact left.same_trace right
    ⟨g.pc.trans h.pc.symm,g.ptr.stack.trans h.ptr.stack.symm,link,g.key.trans h.key.symm,
     g.msg.trans h.msg.symm,g.ptr.scratch.trans h.ptr.scratch.symm,g.ptr.tag.trans h.ptr.tag.symm,
     rfl,keys,rfl,msgs⟩

end Crypto.Secp256k1.Sign.ARM64
