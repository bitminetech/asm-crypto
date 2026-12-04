import Proofs.BlsG1Neg.RISCV64Run
import Proofs.BlsG1Neg.RISCV64FrameTrace

namespace Crypto.BlsG1Neg.RISCV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.Poly1305.RISCV64 (SameLeafAddresses execute)
open Crypto.X25519.Add.RISCV64 (scalar execute_append)

def SamePublic {base : Addr} (a b : Invocation base) : Prop :=
  source a.cpu = source b.cpu ∧ destination a.cpu = destination b.cpu ∧
    a.cpu.reg 2#5 = b.cpu.reg 2#5 ∧ a.cpu.reg 1#5 = b.cpu.reg 1#5

private theorem entry_public (s t : CPU) (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    observations entry s = observations entry t := by
  have moves (cpu : CPU) : observations [scalar (.add 9 0 10) 2, scalar (.add 18 0 11) 2] cpu =
    [[Access.fetch cpu.pc 2], [Access.fetch (cpu.pc + 2#64) 2]] := rfl
  simp only [entry, observations_append, moves, prologue_events, frame_enter, frameBase, pc, sp]

private theorem setup_public (site : Site) (s t : CPU) (pc : s.pc = t.pc) :
    observations (setupCode site) s = observations (setupCode site) t := by
  cases site
  · change [[Access.fetch s.pc 2], [Access.fetch (s.pc + 2#64) 2], [Access.fetch (s.pc + 2#64 + 2#64) 2]] =
      [[Access.fetch t.pc 2], [Access.fetch (t.pc + 2#64) 2], [Access.fetch (t.pc + 2#64 + 2#64) 2]]
    rw [pc]
  · change [[Access.fetch s.pc 4], [Access.fetch (s.pc + 4#64) 4], [Access.fetch (s.pc + 4#64 + 4#64) 2]] =
      [[Access.fetch t.pc 4], [Access.fetch (t.pc + 4#64) 4], [Access.fetch (t.pc + 4#64 + 4#64) 2]]
    rw [pc]

private theorem copy_public (site : Site) (s t : CPU) (pc : s.pc = t.pc)
    (src : s.reg 9#5 = t.reg 9#5) (dst : s.reg 18#5 = t.reg 18#5) :
    observations (copyIterations 6) (copyStart site s) = observations (copyIterations 6) (copyStart site t) := by
  have count (u : CPU) : (copyStart site u).reg 7#5 = 6#64 := by
    simp (config := {decide := true}) [copyStart, CPU.reg, CPU.put]
  rw [copy_trace 6 _ (by decide) (count s), copy_trace 6 _ (by decide) (count t)]
  have view (u : CPU) :
      (copyStart site u).reg 29#5 = u.reg 9#5 + sourceOffset site ∧
        (copyStart site u).reg 30#5 = u.reg 18#5 + sourceOffset site := by
    simp (config := {decide := true}) [copyStart, CPU.reg, CPU.put]
  rw [(view s).1, (view s).2, (view t).1, (view t).2, src, dst]
  change copyEventsSeries (s.pc + setupWidth site) _ _ _ = copyEventsSeries (t.pc + setupWidth site) _ _ _
  rw [pc]

private theorem prefix_observations (s : CPU) :
    observations (wrapperPrefix ++ [call]) s =
      observations entry s ++ observations (setupCode .x) (entered s) ++
        observations (copyIterations 6) (copyStart .x (entered s)) ++ observations (setupCode .z) (firstCopy s) ++
        observations (copyIterations 6) (copyStart .z (firstCopy s)) ++ observations arguments (secondCopy s) ++
        [[Access.fetch (prepared s).pc 4]] := by
  rw [observations_append, prefix_effect]
  unfold wrapperPrefix
  simp only [observations_append, execute_append, entered_effect, copy_setup]
  rfl

private theorem wrapper_public {base : Addr} (lhs rhs : Invocation base) (same : SamePublic lhs rhs) :
    observations (wrapperPrefix ++ [call]) lhs.cpu = observations (wrapperPrefix ++ [call]) rhs.cpu := by
  have pc := lhs.pc.trans rhs.pc.symm
  obtain ⟨src, dst, sp, _⟩ := same
  have entryPC : (entered lhs.cpu).pc = (entered rhs.cpu).pc := congrArg (· + 32#64) pc
  have firstPC : (firstCopy lhs.cpu).pc = (firstCopy rhs.cpu).pc := by
    change (copyRun .x (entered lhs.cpu)).pc = (copyRun .x (entered rhs.cpu)).pc
    rw [(copy_outcome .x _).1, (copy_outcome .x _).1, entryPC]
  have secondPC : (secondCopy lhs.cpu).pc = (secondCopy rhs.cpu).pc := by
    change (copyRun .z (firstCopy lhs.cpu)).pc = (copyRun .z (firstCopy rhs.cpu)).pc
    rw [(copy_outcome .z _).1, (copy_outcome .z _).1, firstPC]
  have argEvents (s : CPU) : observations arguments s = [[Access.fetch s.pc 4], [Access.fetch (s.pc + 4#64) 4]] := rfl
  rw [prefix_observations, prefix_observations, entry_public _ _ pc sp, setup_public .x _ _ entryPC,
    copy_public .x _ _ entryPC
      ((entered_regs _).1.trans (src.trans (entered_regs _).1.symm))
      ((entered_regs _).2.1.trans (dst.trans (entered_regs _).2.1.symm)),
    setup_public .z _ _ firstPC,
    copy_public .z _ _ firstPC
      ((first_copy_regs _).1.trans (src.trans (first_copy_regs _).1.symm))
      ((first_copy_regs _).2.1.trans (dst.trans (first_copy_regs _).2.1.symm)),
    argEvents, argEvents, secondPC, prepared_pc, prepared_pc, pc]

theorem same_trace {base : Addr} {lhs rhs : Invocation base}
    {e₀ a₀ b₀ d₀ l₀ e₁ a₁ b₁ d₁ l₁ : List (List Access)}
    (left : Executed lhs e₀ a₀ b₀ d₀ l₀) (right : Executed rhs e₁ a₁ b₁ d₁ l₁) (same : SamePublic lhs rhs) :
    e₀ ++ ((a₀ ++ b₀) ++ d₀) ++ l₀ = e₁ ++ ((a₁ ++ b₁) ++ d₁) ++ l₁ := by
  have entry := (replay_observes left.path.setup).trans
    ((wrapper_public lhs rhs same).trans (replay_observes right.path.setup).symm)
  have leftReady := ready_call lhs
  have rightReady := ready_call rhs
  have leftReturn := callee_returned lhs leftReady
  have rightReturn := callee_returned rhs rightReady
  obtain ⟨src, dst, sp, _⟩ := same
  have sameStack : frameBase lhs.cpu = frameBase rhs.cpu := congrArg (· - 112#64) sp
  have callee : SameLeafAddresses Crypto.BlsFpNeg.RISCV64.leaf (called lhs.cpu) (called rhs.cpu) := by
    refine ⟨leftReady.pc.trans rightReady.pc.symm, leftReady.link.trans rightReady.link.symm,
      leftReady.stack.trans (sameStack.trans rightReady.stack.symm), ?_, ?_⟩
    · exact leftReady.destination.trans ((congrArg (fun p => Crypto.BlsG1Neg.ARM64.coordinate p 1) dst).trans
        rightReady.destination.symm)
    · exact leftReady.source.trans ((congrArg (fun p => Crypto.BlsG1Neg.ARM64.coordinate p 1) src).trans
        rightReady.source.symm)
  have middle := Crypto.BlsFpNeg.RISCV64.path_public left.callee right.callee callee
  have finish : l₀ = l₁ := by
    rw [replay_observes left.path.finish, replay_observes right.path.finish, epilogue_events, epilogue_events,
      leftReturn.pc, rightReturn.pc, leftReturn.stack, rightReturn.stack, sameStack]
  rw [entry, middle, finish]

end Crypto.BlsG1Neg.RISCV64
