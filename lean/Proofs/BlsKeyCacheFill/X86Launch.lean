import Proofs.BlsKeyCacheFill.Ownership
import Proofs.BlsKeyCacheFill.X86Scan

namespace Crypto.BlsKeyCacheFill.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.Poly1305.X86_64 (execute_append)
set_option maxRecDepth 23000
set_option maxHeartbeats 2800000

variable {s t u : Cpu} {r : Request} {i : Nat}

open Crypto.BlsEthAggregatePubkeys (Stack)
variable {base : Word} {f : Stack}

structure Called (base : Word) (r : Request) (i : Nat) (s t : Cpu) : Prop where
  slot : InSlot r i t
  pc : t.rip = Child.validate.receiver base
  stack : t.regs.get .rsp = s.regs.get .rsp - 8#64
  input : t.regs.get .rdi = (r.input i).base
  output : t.regs.get .rsi = s.regs.get .rsp
  live : t.ms = s.ms
  memory : t.mem = s.mem.writeSize .q (s.regs.get .rsp-8#64) (base+177#64)

theorem launch_effect (a : InSlot r i s) (site : s.rip = base+165#64) (live : s.ms = none) :
    Called base r i s (launch base s) := by
  obtain ⟨h,m,p,key,out⟩ := prepare_effect s live
  have callPC : (prepare s).rip = base + BitVec.ofNat 64 Child.validate.site := by
    rw [p,site,BitVec.add_assoc]
    rfl
  obtain ⟨pc,stack,k,o,_,_,_,_,n,ok⟩ := Child.effect .validate base (prepare s)
  refine ⟨launch_regs (a.keep h) base,pc,?_,k.trans (key.trans a.key),o.trans out,ok.trans h.live,?_⟩
  · rw [launch,stack,h.stack]
  · rw [launch,n,h.stack,m]
    rfl

structure Validated (base : Word) (r : Request) (i : Nat) (f : Stack) (s t : Cpu) : Prop where
  slot : InSlot r i t
  pc : t.rip = base+177#64
  stack : t.regs.get .rsp = f.low
  frame : Held r (byteView s.mem) (byteView t.mem)
  status : t.regs.get .rax = BlsKeyValidatePoint.status (r.keyAt (byteView s.mem) i)
  point : PointResult r i (byteView t.mem) f.low
  live : t.ms = s.ms

theorem Validated.status_now (h : Validated base r i f s t) (room : Space r i f) :
    t.regs.get .rax = BlsKeyValidatePoint.status (r.keyAt (byteView t.mem) i) := by
  have same := h.frame.key room.valid room.active
  rw [same,h.status]

end Crypto.BlsKeyCacheFill.X86_64
