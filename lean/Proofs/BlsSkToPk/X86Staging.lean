import Proofs.BlsSkToPk.X86Decision
import Proofs.BlsSkToPk.X86Prepare
import Proofs.BlsSkToPk.Staged

namespace Crypto.BlsSkToPk.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

structure Pools (base : Val) (s : Cpu) : Prop where
  xyValid : (generatorXY base).Valid
  oneValid : (oneLiteral base).Valid
  gx : (layoutAt s).area.Disjoint (generatorXY base)
  oz : (layoutAt s).area.Disjoint (oneLiteral base)
  literals : Literals (byteView s.mem) (generatorXY base).base (oneLiteral base).base

structure Staging (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = base + 306#64
  stack : t.regs.get .rsp = (layoutAt s).low
  output : t.regs.get .rbp = s.regs.get .rsi
  point : t.regs.get .rdi = (layoutAt s).low + 32#64
  scalar : t.regs.get .rsi = (layoutAt s).low
  result : t.regs.get .rdx = (layoutAt s).low + 176#64
  memory : Staged (layoutAt s) (key s) (byteView (launch base s).mem) (byteView t.mem)
  live : t.ms = none

theorem staging {base : Val} {s t : Cpu} (first : Launched base s (launch base s)) (good : (layoutAt s).Good) (data : Pools base s)
    (h : Selected base s t) (ok : accepted (key s) = true) :
    Staging base s (prepared t) := by
  have pos : t.rip = base+44#64 := by rw [h.pc,destination,ok];rfl
  have c : Placement (t.regs.get .rsp) (base+39320#64) (base+38888#64) := by
    rw [h.stack]
    exact good.placement data.xyValid data.oneValid data.gx data.oz
  have g := prepare t base h.live pos c
  have m := g.memory
  rw [h.stack] at c m
  refine ⟨g.pc,g.stack.trans h.stack,g.output.trans h.output,by rw [g.point,h.stack],
    g.scalar.trans h.stack,by rw [g.result,h.stack],stage ok h.memory c ?_ m,g.live⟩
  apply h.memory.literals good data.literals _ data.xyValid data.oneValid data.gx data.oz
  intro p away
  have eq : (launch base s).mem.read p = s.mem.read p := first.outside good p away
  simp only [byteView,Arm64.Memory.ofFn,eq]

end Crypto.BlsSkToPk.X86_64
