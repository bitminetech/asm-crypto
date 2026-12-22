import Proofs.Secp256k1Sign.RISCVMacInvoke
import Proofs.HMACSHA256.RISCV64Public

namespace Crypto.Secp256k1.Sign.RISCV64
open Crypto.HMACSHA256.RISCV64
open Crypto.RISCV64 (CPU)

set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

theorem mac_child_public {base sp tp xs ys} {s t : CPU} {c d : Mac}
    (g : MacResources base sp s) (h : MacResources base tp t)
    (stack : sp = tp) (sz : shape c = shape d)
    (link : s.reg 1 = t.reg 1)
    (left : EntryTrace base s c.key c.message 200 xs)
    (right : EntryTrace base t d.key d.message 200 ys) : xs = ys := by
  subst tp
  have keys : c.k.size = d.k.size := congrArg Prod.fst sz
  have msgs : c.m.size = d.m.size := congrArg Prod.snd sz
  exact entry_same_trace left right
    ⟨g.pc.trans h.pc.symm,g.ptr.stack.trans h.ptr.stack.symm,link,g.key.trans h.key.symm,
     g.msg.trans h.msg.symm,g.ptr.scratch.trans h.ptr.scratch.symm,g.ptr.tag.trans h.ptr.tag.symm,
     rfl,keys,rfl,msgs⟩

end Crypto.Secp256k1.Sign.RISCV64
