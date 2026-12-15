import Proofs.BlsEthAggregatePubkeys.RISCVPrologue
import Proofs.BlsEthAggregatePubkeys.RISCVArgs

namespace Crypto.BlsEthAggregatePubkeys.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Invert.RISCV64 (execute)

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

def launch (_base : Addr) (s : CPU) := Child.aggregate.entered (execute capture s)

structure Launched (base : Addr) (s t : CPU) : Prop where
  pc : t.pc = Child.aggregate.receiver base
  link : t.reg 1#5 = Child.aggregate.link base
  stack : t.reg 2#5 = (layoutAt s).low
  input : t.reg 10#5 = s.reg 10#5
  point : t.reg 11#5 = (layoutAt s).low
  output : t.reg 18#5 = s.reg 11#5
  memory : t.mem = (saved s).mem

theorem launch_effect (base : Addr) (s : CPU) (pc : s.pc = base) :
    Launched base s (launch base s) := by
  have h := capture_effect s
  obtain ⟨pos,ret,sp,src,dst,_,m,out⟩ := Child.aggregate.effect base (execute capture s) (by rw [h.pc,pc]; rfl)
  exact ⟨pos,ret,sp.trans h.stack,src.trans h.input,dst.trans (h.point.trans h.stack),
    out.trans h.output,m.trans h.memory⟩

end Crypto.BlsEthAggregatePubkeys.RISCV64
