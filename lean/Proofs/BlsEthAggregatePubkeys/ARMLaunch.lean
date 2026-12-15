import Proofs.BlsEthAggregatePubkeys.ARMPrologue
import Proofs.BlsEthAggregatePubkeys.ARMFrame

namespace Crypto.BlsEthAggregatePubkeys.ARM64
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (frameMem)
open Crypto.Baseline (Address)

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

def launch (base : Address) (s : State) := Child.aggregate.entered (runDecoded capture s)

structure Launched (base : Address) (s t : State) : Prop where
  pc : t.pc = Child.aggregate.receiver base
  link : t.readReg64 .lr = Child.aggregate.link base
  stack : t.sp = (layoutAt s).low
  input : t.readReg64 .x0 = s.readReg64 .x0
  point : t.readReg64 .x1 = (layoutAt s).low
  output : t.readReg64 .x20 = s.readReg64 .x1
  memory : t.mem = frameMem s 96#64
  live : t.status = s.status

theorem launch_effect (base : Address) (s : State) (pc : s.pc = base)
    (aligned : s.spAligned = true)
    (frameAligned : (s.sp - 96#64) &&& 15#64 = 0#64)
    (writable : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    Launched base s (launch base s) := by
  have h := capture_effect s aligned frameAligned writable
  obtain ⟨pos,ret,sp,src,dst,_,out,m,live⟩ := Child.aggregate.effect base (runDecoded capture s) (by rw [h.pc,pc]; rfl)
  exact ⟨pos,ret,sp.trans h.stack,src.trans h.source,dst.trans (h.point.trans h.stack),
    out.trans h.output,m.trans h.memory,live.trans h.live⟩

end Crypto.BlsEthAggregatePubkeys.ARM64
