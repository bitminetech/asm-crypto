import Proofs.BlsG2Neg.RISCV64Result
import Proofs.BlsG1Neg.RISCV64FrameTrace

namespace Crypto.BlsG2Neg.RISCV64

open Crypto.RISCV64 (Addr CPU Access Reg)
open Crypto.BlsG1Neg.RISCV64 (observations observations_append frame_enter frameBase prologue_events
  copyIterations copyEventsSeries copy_trace replay_observes restoreLoads restore_load_trace frameEvents)
open Crypto.Poly1305.RISCV64 (SameLeafAddresses execute)
open Crypto.X25519.Add.RISCV64 (scalar execute_append)

def SamePublic {base : Addr} (a b : Invocation base) : Prop :=
  source a.cpu = source b.cpu ∧ destination a.cpu = destination b.cpu ∧
    a.cpu.reg 2#5 = b.cpu.reg 2#5 ∧ a.cpu.reg 1#5 = b.cpu.reg 1#5

private theorem entry_public (s t : CPU) (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    observations entry s = observations entry t := by
  have moves (cpu : CPU) : observations [scalar (.add 9 0 11) 2, scalar (.add 18 0 10) 2] cpu =
    [[Access.fetch cpu.pc 2], [Access.fetch (cpu.pc + 2#64) 2]] := rfl
  have sameCode : prologue = Crypto.BlsG1Neg.RISCV64.prologue := rfl
  simp only [entry, sameCode, observations_append, moves, prologue_events, frame_enter, frameBase, pc, sp]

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
    (dst : s.reg 9#5 = t.reg 9#5) (src : s.reg 18#5 = t.reg 18#5) :
    observations (copyIterations 12) (copyStart site s) = observations (copyIterations 12) (copyStart site t) := by
  have count (u : CPU) : (copyStart site u).reg 7#5 = 12#64 := by
    simp (config := {decide := true}) [copyStart, CPU.reg, CPU.put]
  rw [copy_trace 12 _ (by decide) (count s), copy_trace 12 _ (by decide) (count t)]
  have view (u : CPU) :
      (copyStart site u).reg 29#5 = u.reg 18#5 + sourceOffset site ∧
        (copyStart site u).reg 30#5 = u.reg 9#5 + sourceOffset site := by
    simp (config := {decide := true}) [copyStart, CPU.reg, CPU.put]
  rw [(view s).1, (view s).2, (view t).1, (view t).2, src, dst]
  change copyEventsSeries (s.pc + setupWidth site) _ _ _ = copyEventsSeries (t.pc + setupWidth site) _ _ _
  rw [pc]

private theorem prefix_observations (s : CPU) :
    observations (wrapperPrefix ++ [call]) s =
      observations entry s ++ observations (setupCode .x) (entered s) ++
        observations (copyIterations 12) (copyStart .x (entered s)) ++ observations (setupCode .z) (firstCopy s) ++
        observations (copyIterations 12) (copyStart .z (firstCopy s)) ++ observations arguments (secondCopy s) ++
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
      ((entered_regs _).1.trans (dst.trans (entered_regs _).1.symm))
      ((entered_regs _).2.1.trans (src.trans (entered_regs _).2.1.symm)),
    setup_public .z _ _ firstPC,
    copy_public .z _ _ firstPC
      ((first_copy_regs _).1.trans (dst.trans (first_copy_regs _).1.symm))
      ((first_copy_regs _).2.1.trans (src.trans (first_copy_regs _).2.1.symm)),
    argEvents, argEvents, secondPC, prepared_pc, prepared_pc, pc]

private theorem load_pc (slots : List (Reg × Nat)) (s : CPU) :
    (execute (restoreLoads slots) s).pc = s.pc + BitVec.ofNat 64 (2 * slots.length) := by
  induction slots generalizing s with
  | nil => exact (BitVec.add_zero _).symm
  | cons slot tail ih =>
    obtain ⟨r, i⟩ := slot
    let next := (s.advance 2).put r (s.mem.read64 (s.reg 2#5 + BitVec.ofNat 64 (8 * i)))
    change (execute (restoreLoads tail) next).pc = _
    rw [ih]
    change s.pc + 2#64 + BitVec.ofNat 64 (2 * tail.length) = _
    simp only [List.length_cons, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    rw [BitVec.add_comm (2#64) (BitVec.ofNat 64 (2 * tail.length))]

private theorem epilogue_events (s : CPU) :
    observations afterCall s = frameEvents false s.pc (s.reg 2#5) saved.zipIdx ++
      [[.fetch (s.pc + 26#64) 2], [.fetch (s.pc + 28#64) 2]] := by
  change observations (restoreLoads saved.zipIdx ++ [scalar (.addi 2 2 112) 2, scalar .ret 2]) s = _
  rw [observations_append, restore_load_trace _ _ (by decide +kernel)]
  let t := execute (restoreLoads saved.zipIdx) s
  have pc : t.pc = s.pc + 26#64 := load_pc saved.zipIdx s
  change _ ++ [[Access.fetch t.pc 2], [Access.fetch (t.pc + 2#64) 2]] = _
  rw [pc, BitVec.add_assoc]
  rfl

theorem same_trace {base : Addr} {lhs rhs : Invocation base}
    {early₀ mid₀ late₀ early₁ mid₁ late₁ : List (List Access)}
    (left : Executed lhs early₀ mid₀ late₀) (right : Executed rhs early₁ mid₁ late₁) (same : SamePublic lhs rhs) :
    early₀ ++ mid₀ ++ late₀ = early₁ ++ mid₁ ++ late₁ := by
  have entry := (replay_observes left.setup).trans
    ((wrapper_public lhs rhs same).trans (replay_observes right.setup).symm)
  have leftReady := ready_call lhs
  have rightReady := ready_call rhs
  have leftReturn := callee_returned lhs leftReady
  have rightReturn := callee_returned rhs rightReady
  obtain ⟨src, dst, sp, _⟩ := same
  have sameStack : frameBase lhs.cpu = frameBase rhs.cpu := congrArg (· - 112#64) sp
  have callee : Crypto.BlsFp2NegStandard.RISCV64.SamePublic (called lhs.cpu) (called rhs.cpu) := by
    refine ⟨leftReady.pc.trans rightReady.pc.symm,
      leftReady.stack.trans (sameStack.trans rightReady.stack.symm),
      leftReady.link.trans rightReady.link.symm, ?_, ?_⟩
    · rw [leftReady.destination, rightReady.destination, dst]
    · rw [leftReady.source, rightReady.source, src]
  have middle : mid₀ = mid₁ := left.childEvents.trans
    ((Crypto.BlsFp2NegStandard.RISCV64.public_trace leftReady.boundary rightReady.boundary callee).trans right.childEvents.symm)
  have finish : late₀ = late₁ := by
    rw [replay_observes left.suffix, replay_observes right.suffix, epilogue_events, epilogue_events,
      leftReturn.pc, rightReturn.pc, leftReturn.stack, rightReturn.stack, sameStack]
  rw [entry, middle, finish]

end Crypto.BlsG2Neg.RISCV64
