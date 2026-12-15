import Proofs.BlsKeyCacheFill.Ownership
import Proofs.BlsKeyCacheFill.RISCVScan

namespace Crypto.BlsKeyCacheFill.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (execute)
set_option maxRecDepth 23000
set_option maxHeartbeats 2800000

variable {s t u : CPU} {r : Request} {i : Nat}

open Crypto.BlsEthAggregatePubkeys (Stack)
variable {base : Word} {f : Stack}

structure Called (base : Word) (r : Request) (i : Nat) (s t : CPU) : Prop where
  slot : InSlot r i t
  pc : t.pc = Child.validate.receiver base
  stack : t.reg 2#5 = s.reg 2#5
  input : t.reg 10#5 = (r.input i).base
  output : t.reg 11#5 = s.reg 2#5
  link : t.reg 1#5 = base+142#64
  memory : t.mem = s.mem

theorem launch_effect (a : InSlot r i s) (site : s.pc = base+134#64) :
    Called base r i s (launch base s) := by
  obtain ⟨h,m,p,key,out⟩ := prepare_effect s
  have callPC : (prepare s).pc = base + BitVec.ofNat 64 Child.validate.site := by
    rw [p,site,BitVec.add_assoc]
    rfl
  obtain ⟨pc,lr,stack,k,o,_,n,_,_,_⟩ := Child.effect .validate base (prepare s) callPC
  exact ⟨launch_regs (a.keep h) base,pc,stack.trans h.stack,k.trans (key.trans a.key),o.trans out,lr,n.trans m⟩

structure Validated (base : Word) (r : Request) (i : Nat) (f : Stack) (s t : CPU) : Prop where
  slot : InSlot r i t
  pc : t.pc = base+142#64
  stack : t.reg 2#5 = f.low
  frame : Held r s.mem t.mem
  status : t.reg 10#5 = BlsKeyValidatePoint.status (r.keyAt s.mem i)
  point : PointResult r i t.mem f.low

theorem Validated.status_now (h : Validated base r i f s t) (room : Space r i f) :
    t.reg 10#5 = BlsKeyValidatePoint.status (r.keyAt t.mem i) := by
  have same := h.frame.key room.valid room.active
  rw [same,h.status]

end Crypto.BlsKeyCacheFill.RISCV64
