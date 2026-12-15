import Proofs.BlsKeyCacheFill.Ownership
import Proofs.BlsKeyCacheFill.ARMScan

namespace Crypto.BlsKeyCacheFill.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (run_append)
set_option maxRecDepth 23000
set_option maxHeartbeats 2800000

variable {s t u : State} {r : Request} {i : Nat}

open Crypto.BlsEthAggregatePubkeys (Stack)
variable {base : Word} {f : Stack}

structure Called (base : Word) (r : Request) (i : Nat) (s t : State) : Prop where
  slot : InSlot r i t
  pc : t.pc = Child.validate.receiver base
  stack : t.sp = s.sp
  input : t.readReg64 .x0 = (r.input i).base
  output : t.readReg64 .x1 = s.sp
  link : t.readReg64 .lr = base+216#64
  live : t.status = s.status
  memory : t.mem = s.mem

theorem launch_effect (a : InSlot r i s) (site : s.pc = base+204#64) :
    Called base r i s (launch base s) := by
  obtain ⟨h,m,p,key,out⟩ := prepare_effect s
  have callPC : (prepare s).pc = base + BitVec.ofNat 64 Child.validate.site := by
    rw [p,site,BitVec.add_assoc]
    rfl
  obtain ⟨pc,lr,stack,k,o,_,_,_,_,n,run⟩ := Child.effect .validate base (prepare s) callPC
  exact ⟨launch_regs (a.keep h) base,pc,stack.trans h.stack,k.trans (key.trans a.key),o.trans out,
    lr,run.trans h.live,n.trans m⟩

structure Validated (base : Word) (r : Request) (i : Nat) (f : Stack) (s t : State) : Prop where
  slot : InSlot r i t
  pc : t.pc = base+216#64
  stack : t.sp = f.low
  frame : Held r s.mem t.mem
  status : t.readReg64 .x0 = BlsKeyValidatePoint.status (r.keyAt s.mem i)
  point : PointResult r i t.mem f.low
  live : t.status = s.status

theorem Validated.status_now (h : Validated base r i f s t) (room : Space r i f) :
    t.readReg64 .x0 = BlsKeyValidatePoint.status (r.keyAt t.mem i) := by
  have same := h.frame.key room.valid room.active
  rw [same,h.status]

end Crypto.BlsKeyCacheFill.ARM64
