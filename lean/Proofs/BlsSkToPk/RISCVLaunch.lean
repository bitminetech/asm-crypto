import Proofs.BlsSkToPk.RISCVPrologue
import Proofs.BlsSkToPk.RISCVSecret

namespace Crypto.BlsSkToPk.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Invert.RISCV64 (execute)

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

def launch (base : Addr) (s : CPU) := Child.secret.entered (execute capture s)

structure Launched (base : Addr) (s t : CPU) : Prop where
  pc : t.pc = Child.secret.receiver base
  link : t.reg 1#5 = Child.secret.link base
  stack : t.reg 2#5 = (layoutAt s).low
  input : t.reg 10#5 = s.reg 10#5
  scalar : t.reg 11#5 = (layoutAt s).low
  output : t.reg 18#5 = s.reg 11#5
  memory : t.mem = (saved s).mem

theorem launch_effect (base : Addr) (s : CPU) (pc : s.pc = base) :
    Launched base s (launch base s) := by
  have h := capture_effect s
  obtain ⟨pos,ret,sp,src,dst,_,m,out⟩ := Child.secret.effect base (execute capture s) (by rw [h.pc,pc]; rfl)
  exact ⟨pos,ret,sp.trans h.stack,src.trans h.input,dst.trans (h.scalar.trans h.stack),
    out.trans h.output,m.trans h.memory⟩

end Crypto.BlsSkToPk.RISCV64
