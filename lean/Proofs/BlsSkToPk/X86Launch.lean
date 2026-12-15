import Proofs.BlsSkToPk.X86Prologue
import Proofs.BlsSkToPk.X86Secret

namespace Crypto.BlsSkToPk.X86_64
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (pushedMemory)

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

def launch (base : Val) (s : Cpu) := Child.secret.entered base (execute capture s)

structure Launched (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = Child.secret.receiver base
  stack : t.regs.get .rsp = (layoutAt s).low - 8#64
  input : t.regs.get .rdi = s.regs.get .rdi
  scalar : t.regs.get .rsi = (layoutAt s).low
  output : t.regs.get .rbp = s.regs.get .rsi
  memory : t.mem = (pushedMemory s 6).writeSize .q ((layoutAt s).low - 8#64) (Child.secret.link base)
  live : t.ms = none

theorem launch_effect (base : Val) (s : Cpu) (live : s.ms = none) :
    Launched base s (launch base s) := by
  have h := capture_effect s live
  obtain ⟨pos,sp,src,dst,_,out,m,l⟩ := Child.secret.effect base (execute capture s)
  rw [h.stack] at sp m
  rw [h.memory] at m
  exact ⟨pos,sp,src.trans h.input,dst.trans (h.scratch.trans h.stack),out.trans h.outputSaved,m,l.trans h.live⟩

end Crypto.BlsSkToPk.X86_64
