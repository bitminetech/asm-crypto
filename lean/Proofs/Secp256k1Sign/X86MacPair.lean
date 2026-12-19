import Proofs.Secp256k1Sign.X86MacInvoke
import Proofs.HMACSHA256.X86EntryProfileSchedule

namespace Crypto.Secp256k1.Sign.X86_64
open Crypto.HMACSHA256.X86_64
open X86

set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

theorem serial_trace {fast os base a s c m scope o}
    (run : ProfileEntrySerial fast os base a s c m 56 200 scope o) :
    ∃ events, EntryTrace fast os base s c m 56 200 a events := by
  cases run with
  | short small _ _ _ => exact ⟨_,.short small⟩
  | full room _ _ keyRun keyArgs _ _ _ _ _ _ finishRun _ finishArgs _ _ _ _ _ _ =>
    obtain ⟨after,body,_,_,_⟩ := finishRun
    exact ⟨_,.full room keyRun keyArgs body finishArgs⟩

theorem mac_child_public {fast os base sp tp a b xs ys} {s t : Cpu} {c d : Mac}
    (g : MacResources fast os base sp s a) (h : MacResources fast os base tp t b)
    (stack : sp = tp) (sz : shape c = shape d)
    (left : EntryTrace fast os base s c.key c.message 56 200 a xs)
    (right : EntryTrace fast os base t d.key d.message 56 200 b ys) : xs = ys := by
  subst tp
  have keys : c.k.size = d.k.size := congrArg Prod.fst sz
  have msgs : c.m.size = d.m.size := congrArg Prod.snd sz
  exact left.same_trace right
    ⟨g.ptr.stack.trans h.ptr.stack.symm,g.key.trans h.key.symm,
     g.msg.trans h.msg.symm,g.ptr.scratch.trans h.ptr.scratch.symm,g.ptr.tag.trans h.ptr.tag.symm,
     rfl,keys,rfl,msgs⟩

end Crypto.Secp256k1.Sign.X86_64
