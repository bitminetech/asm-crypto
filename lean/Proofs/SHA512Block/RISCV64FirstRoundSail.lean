import Proofs.SHA512Block.RISCV64FirstRound
import Proofs.SHA512Block.SailFirstRoundDecode
import Proofs.Poly1305.RISCV64Fragments
import Proofs.Poly1305.RISCV64SailSchedule

namespace Crypto.SHA512Block.RISCV64

open Crypto.Poly1305.RISCV64
open Crypto.RISCV64 (CPU Addr Access MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.Reference.SHA512Block (round)
open Crypto.Keccak256 (byteLength)

set_option maxRecDepth 8192 in
theorem firstRound_path_checked : checkFragment firstRoundImage 0 firstRound = true := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem firstRound_scalar_checked :
    (firstRoundImage.all fun bytes => (decodeChunk bytes).any validPoly) = true := by
  decide +kernel

theorem firstRound_replay (s : CPU) (bytes : loaded firstRoundImage s.pc s)
    (codeGrants : CodeGrants firstRoundImage s.pc s) (dataGrants : DataGrants firstRound s) :
    ∃ events, Replay firstRoundImage s.pc s firstRound events (execute firstRound s) := by
  exact fragment_replay firstRound_path_checked (by simp) bytes codeGrants dataGrants

theorem firstRound_scheduled_sail {base : Addr} {P : Addr → Prop} {env : MemorySchedule P}
    {tick : Nat} {s out : CPU} {events : List (List Access)}
    (path : ScheduledExecution firstRoundImage base env tick s firstRound events out)
    (facts : SailScheduleFacts firstRoundImage base env tick s firstRound)
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m s) :
    ∃ actual, OpSchedule polyInstruction Op.width Op.step Op.accesses env tick m s events actual out ∧
      StateAgrees actual out ∧ SystemRegistersAgree m actual := by
  apply path.to_sail facts firstRound_scalar_checked _ board view
  intro machine i profile inside
  apply firstroundDecodeAtStarts machine profile i
  have starts : (List.range firstRoundImage.length) = checkedFirstRoundStarts :=
    Option.some.inj firstroundDecodeStartsComplete
  rw [← starts]
  exact List.mem_range.mpr inside


def unchangedMemory : MemorySchedule (fun _ => True) where
  advance _ s := s.mem
  preserves _ _ _ _ := rfl

theorem Replay.unchangedMemory {image : List (Array UInt8)} {base : Addr} {s out : CPU}
    {ops : List Op} {events : List (List Access)}
    (path : Replay image base s ops events out) (tick : Nat) :
    ScheduledExecution image base unchangedMemory tick s ops events out := by
  induction path generalizing tick with
  | nil => exact .nil _ _
  | step fetched grants _ ih => exact .step fetched grants (ih (tick + 1))

/-- Native execution of the first compression round in an unchanged RAM
snapshot. The placement supplies the extra halfword fetched on RV64. -/
theorem firstRound_sail (s : CPU) (bytes : loaded firstRoundImage s.pc s)
    (code : CodeGrants firstRoundImage s.pc s) (grants : DataGrants firstRound s)
    (placement : ChunkCodePlacement firstRoundImage s.pc s.mem)
    (dataWindow : ∀ events, Replay firstRoundImage s.pc s firstRound events (execute firstRound s) →
      ∀ step ∈ events, ∀ a ∈ step, a.isData = true → RAMWindow a.span.1 a.span.2)
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m s) :
    ∃ events actual, OpSchedule polyInstruction Op.width Op.step Op.accesses unchangedMemory 0
        m s events actual (execute firstRound s) ∧
      StateAgrees actual (execute firstRound s) ∧ SystemRegistersAgree m actual ∧
      rotatedState (workingState (execute firstRound s)) =
        round (currentMessage s) (currentConstant s) (workingState s) := by
  obtain ⟨events, replay⟩ := firstRound_replay s bytes code grants
  let scheduled := Replay.unchangedMemory replay 0
  have facts := scheduled.placement bytes placement (fun _ _ => trivial)
    (fun _ _ h => h) (dataWindow events replay)
  obtain ⟨actual, run, related, system⟩ := firstRound_scheduled_sail scheduled facts board view
  exact ⟨events, actual, run, related, system, firstRound_state s⟩

end Crypto.SHA512Block.RISCV64
