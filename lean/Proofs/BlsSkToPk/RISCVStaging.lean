import Proofs.BlsSkToPk.RISCVDecision
import Proofs.BlsSkToPk.RISCVPrepare
import Proofs.BlsSkToPk.Staged

namespace Crypto.BlsSkToPk.RISCV64
open Crypto.RISCV64 (CPU Addr)
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

structure Pools (s : CPU) : Prop where
  xyValid : (generatorXY s.pc).Valid
  oneValid : (oneLiteral s.pc).Valid
  gx : (layoutAt s).area.Disjoint (generatorXY s.pc)
  oz : (layoutAt s).area.Disjoint (oneLiteral s.pc)
  literals : Literals s.mem (generatorXY s.pc).base (oneLiteral s.pc).base

structure Staging (s t : CPU) : Prop where
  pc : t.pc = s.pc + 118#64
  stack : t.reg 2#5 = (layoutAt s).low
  output : t.reg 18#5 = s.reg 11#5
  point : t.reg 10#5 = (layoutAt s).low + 32#64
  scalar : t.reg 11#5 = (layoutAt s).low
  result : t.reg 12#5 = (layoutAt s).low + 176#64
  memory : Staged (layoutAt s) (key s) (launched s).mem t.mem


theorem staging {s t : CPU} (first : Launched s.pc s (launched s)) (good : (layoutAt s).Good) (data : Pools s)
    (h : Selected s t) (ok : accepted (key s) = true) :
    Staging s (prepared t) := by
  have pos : t.pc = s.pc+42#64 := by rw [h.pc,destination,ok];rfl
  have c : Placement (t.reg 2#5) (s.pc+25648#64) (s.pc+25216#64) := by
    rw [h.stack]
    exact good.placement data.xyValid data.oneValid data.gx data.oz
  have g := prepare t s.pc pos c
  have m := g.memory
  rw [h.stack] at c m
  refine ⟨g.pc,g.stack.trans h.stack,g.output.trans h.output,by rw [g.point,h.stack],
    g.scalar.trans h.stack,by rw [g.result,h.stack],stage ok h.memory c ?_ m⟩
  apply h.memory.literals good data.literals _ data.xyValid data.oneValid data.gx data.oz
  exact first.outside good

end Crypto.BlsSkToPk.RISCV64
