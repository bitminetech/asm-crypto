import Proofs.SHA512Block.RISCV64BorrowedSHA
import Proofs.SHA512Block.RISCV64ScheduleReference
import Proofs.SHA512Block.RISCV64FirstRoundSail
import Proofs.SHA512Block.SailSHA512ScheduleIterationDecode

namespace Crypto.SHA512Block.RISCV64

open Crypto.Poly1305.RISCV64
open Crypto.RISCV64 (CPU Addr Access MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.Reference.SHA512Block (Block messageSchedule)

def scheduleIterations : Nat → List Op
  | 0 => []
  | n + 1 => scheduleIteration ++ scheduleIterations n

set_option maxRecDepth 8192 in
theorem scheduleIteration_checked :
    checkFragment scheduleIterationImage 0 scheduleIteration = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem scheduleIteration_scalar :
    (scheduleIterationImage.all fun bytes => (decodeChunk bytes).any validPoly) = true := by
  decide +kernel

theorem scheduleIteration_replay (s : CPU)
    (image : loaded scheduleIterationImage s.pc s) (exec : CodeGrants scheduleIterationImage s.pc s)
    (grants : DataGrants scheduleIteration s) :
    ∃ events, Replay scheduleIterationImage s.pc s scheduleIteration events (execute scheduleIteration s) :=
  fragment_replay scheduleIteration_checked (by simp) image exec grants

attribute [local irreducible] scheduleIteration

theorem schedule_replay (n : Nat) (s : CPU) (fit : n ≤ 64)
    (count : s.reg 28#5 = BitVec.ofNat 64 n)
    (image : loaded scheduleIterationImage s.pc s) (exec : CodeGrants scheduleIterationImage s.pc s)
    (grants : DataGrants (scheduleIterations n) s) :
    ∃ events, Replay scheduleIterationImage s.pc s (scheduleIterations n) events (runSchedule n s) := by
  induction n generalizing s with
  | zero => exact ⟨[], .nil s⟩
  | succ n ih =>
    simp only [scheduleIterations, dataGrants_append] at grants
    let next := execute scheduleIteration s
    obtain ⟨front, unfolded⟩ := scheduleIteration_replay s image exec grants.1
    have nextFacts := scheduleIteration_effect s n (by omega) count
    by_cases last : n = 0
    · subst n
      exact ⟨front ++ [], unfolded.append (.nil next)⟩
    · have pc : next.pc = s.pc := by
        change (execute scheduleIteration s).pc = s.pc
        rw [nextFacts.2.2.2]
        simp [last]
      have ready := unfolded.keeps_code image exec
      have loadedNext : loaded scheduleIterationImage next.pc next := pc ▸ ready.1
      have execNext : CodeGrants scheduleIterationImage next.pc next := pc ▸ ready.2
      obtain ⟨rest, ran⟩ := ih next (by omega) nextFacts.2.2.1 loadedNext execNext grants.2
      have linked : Replay scheduleIterationImage s.pc next (scheduleIterations n) rest (runSchedule n next) :=
        pc ▸ ran
      exact ⟨front ++ rest, unfolded.append linked⟩

theorem schedule_scheduled_sail {base : Addr} {P : Addr → Prop} {env : MemorySchedule P}
    {tick : Nat} {s out : CPU} {ops : List Op} {events : List (List Access)}
    (path : ScheduledExecution scheduleIterationImage base env tick s ops events out)
    (facts : SailScheduleFacts scheduleIterationImage base env tick s ops)
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m s) :
    ∃ actual, OpSchedule polyInstruction Op.width Op.step Op.accesses env tick m s events actual out ∧
      StateAgrees actual out ∧ SystemRegistersAgree m actual := by
  apply path.to_sail facts scheduleIteration_scalar _ board view
  intro machine i profile inside
  apply sha512scheduleiterationDecodeAtStarts machine profile i
  have starts : (List.range scheduleIterationImage.length) = checkedSHA512ScheduleIterationStarts :=
    Option.some.inj sha512scheduleiterationDecodeStartsComplete
  rw [← starts]
  exact List.mem_range.mpr inside

/-- The native schedule loop extends the sixteen input words in place. Its
sixty-four loop iterations execute in upstream Sail with the checked image. -/
theorem schedule_sail (s : CPU) (block : Block) (base : Addr)
    (counter : s.reg 28#5 = 64#64) (pointer : s.reg 25#5 = base + 128#64)
    (words : StoredSchedule s.mem base block.toArray)
    (image : loaded scheduleIterationImage s.pc s) (exec : CodeGrants scheduleIterationImage s.pc s)
    (grants : DataGrants (scheduleIterations 64) s)
    (placement : ChunkCodePlacement scheduleIterationImage s.pc s.mem)
    (window : ∀ events, Replay scheduleIterationImage s.pc s (scheduleIterations 64) events (runSchedule 64 s) →
      ∀ step ∈ events, ∀ a ∈ step, a.isData = true → RAMWindow a.span.1 a.span.2)
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m s) :
    ∃ events actual, OpSchedule polyInstruction Op.width Op.step Op.accesses unchangedMemory 0
        m s events actual (runSchedule 64 s) ∧
      StateAgrees actual (runSchedule 64 s) ∧ SystemRegistersAgree m actual ∧
      StoredSchedule (runSchedule 64 s).mem base (messageSchedule block) := by
  obtain ⟨events, replay⟩ := schedule_replay 64 s (by decide) counter image exec grants
  let scheduled := Crypto.SHA512Block.RISCV64.Replay.unchangedMemory replay 0
  have facts := scheduled.placement image placement (fun _ _ => trivial)
    (fun _ _ h => h) (window events replay)
  obtain ⟨actual, run, related, system⟩ := schedule_scheduled_sail scheduled facts board view
  refine ⟨events, actual, run, related, system, ?_⟩
  rw [(runSchedule_effect 64 s (by decide) counter).1, pointer]
  exact extendSeedSchedule block s.mem base words

theorem schedule_borrowed_decode (machine : Machine) (i : Nat) (profile : DecodeProfile machine)
    (inside : i < scheduleIterationImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk scheduleIterationImage machine i := by
  apply sha512scheduleiterationDecodeAtStarts machine profile i
  have starts : (List.range scheduleIterationImage.length) = checkedSHA512ScheduleIterationStarts :=
    Option.some.inj sha512scheduleiterationDecodeStartsComplete
  rw [← starts]
  exact List.mem_range.mpr inside

set_option maxRecDepth 8192 in
theorem schedule_borrowed {scope : Crypto.Baseline.BorrowScope} (s : CPU) (counter : s.reg 28#5 = 64#64)
    (place : SegmentAccess scheduleIterationImage (scheduleIterations 64) s (runSchedule 64 s)) : ScopedSeedPhase scope s (runSchedule 64 s) := by
  obtain ⟨events, path⟩ := schedule_replay 64 s (by decide) counter place.imageBytes place.executable place.grants
  exact ScopedSeedPhase.replay place path scheduleIteration_scalar schedule_borrowed_decode

end Crypto.SHA512Block.RISCV64
