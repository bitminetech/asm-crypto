import Proofs.BlsSkToPk.ARMSelected
import Proofs.BlsSkToPk.ARMPrepare
import Proofs.BlsSkToPk.Staged

namespace Crypto.BlsSkToPk.ARM64
open Arm64 (State)
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

structure Staging (base : Address) (s t : State) : Prop where
  pc : t.pc = base + 164#64
  stack : t.sp = (layoutAt s).low
  output : t.readReg64 .x20 = s.readReg64 .x1
  point : t.readReg64 .x0 = (layoutAt s).low + 32#64
  scalar : t.readReg64 .x1 = (layoutAt s).low
  result : t.readReg64 .x2 = (layoutAt s).low + 176#64
  memory : Staged (layoutAt s) (key s) (launch base s).mem t.mem
  live : t.status = .Running

theorem staging {base : Address} {s t : State} (r : Resources base s)
    (run : Crypto.ARM64.Linked.LinkedExecution (imageAt base) s (decisionTrace base s) t)
    (h : Selected base s t) (ok : accepted (key s) = true) :
    Crypto.ARM64.Linked.LinkedExecution (imageAt base) t (prepareTrace base (layoutAt s).low) (prepared t) ∧
    Staging base s (prepared t) := by
  have pos : t.pc = base+56#64 := by rw [h.pc,destination,ok];rfl
  obtain ⟨c,xy,z⟩ := preparation r h run
  have g := prepare t base pos c xy z
  have exe := prepare_path t base pos h.live (run.keeps_code r.loaded) c xy z
  rw [h.stack] at exe
  refine ⟨exe,?_⟩
  have m := g.memory
  rw [h.stack] at c m
  refine ⟨g.pc,g.stack.trans h.stack,g.output.trans h.output,by rw [g.point,h.stack],
    g.scalar.trans h.stack,by rw [g.result,h.stack],stage ok h.memory c ?_ m,g.live.trans h.live⟩
  have first := launch_effect base s r.pc r.aligned r.frameAligned r.writable
  exact h.memory.literals r.good r.literals (first.outside r.good) r.xyValid r.oneValid
    (fun p x => r.stackSeparate p x.1 (.inr (.inr (.inr (.inr (.inl x.2))))))
    (fun p x => r.stackSeparate p x.1 (.inr (.inr (.inr (.inr (.inr (.inl x.2)))))))

end Crypto.BlsSkToPk.ARM64
