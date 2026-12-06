import Proofs.SHA512Block.RISCV64BorrowedSHA
import Proofs.SHA512Block.RISCV64RoundEntry
import Proofs.SHA512Block.RISCV64FirstRoundSail
import Proofs.SHA512Block.SailSHA512FeedForwardDecode
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

namespace Crypto.SHA512Block.RISCV64

open Crypto.Poly1305.RISCV64
open Crypto.RISCV64 (CPU Addr Access MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256.ARM64 (writeWords_word)

set_option maxRecDepth 8192 in
theorem feedForward_checked : checkFragment feedForwardImage 0 (feedWords 8) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem feedForward_scalar :
    (feedForwardImage.all fun bytes => (decodeChunk bytes).any validPoly) = true := by decide +kernel

theorem feedForward_reference (s : CPU) (i : Fin 8) :
    (execute (feedWords 8) s).mem.read64 (digestPointer s + BitVec.ofNat 64 (8 * i.val)) =
      ((inputHash s).addWords (workingState s)).words.get i := by
  rw [(feedWords_effect s 8 (by decide)).memory, writeWords_word _ _ _ 8 i.val i.isLt (by decide)]
  fin_cases i <;>
    simp [sumWord, digestPointer, inputHash, workingState, workingReg,
      Crypto.Reference.SHA512Block.State.words, Crypto.Reference.SHA512Block.State.addWords, Vector.get]

theorem feedForward_scheduled_sail {base : Addr} {P : Addr → Prop} {env : MemorySchedule P}
    {tick : Nat} {s out : CPU} {events : List (List Access)}
    (path : ScheduledExecution feedForwardImage base env tick s (feedWords 8) events out)
    (facts : SailScheduleFacts feedForwardImage base env tick s (feedWords 8))
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m s) :
    ∃ actual, OpSchedule polyInstruction Op.width Op.step Op.accesses env tick m s events actual out ∧
      StateAgrees actual out ∧ SystemRegistersAgree m actual := by
  apply path.to_sail facts feedForward_scalar _ board view
  intro machine i profile inside
  apply sha512feedforwardDecodeAtStarts machine profile i
  have starts : (List.range feedForwardImage.length) = checkedSHA512FeedForwardStarts :=
    Option.some.inj sha512feedforwardDecodeStartsComplete
  rw [← starts]
  exact List.mem_range.mpr inside

theorem feedForward_sail (s : CPU)
    (image : loaded feedForwardImage s.pc s) (exec : CodeGrants feedForwardImage s.pc s)
    (grants : DataGrants (feedWords 8) s)
    (placement : ChunkCodePlacement feedForwardImage s.pc s.mem)
    (window : ∀ events, Replay feedForwardImage s.pc s (feedWords 8) events (execute (feedWords 8) s) →
      ∀ step ∈ events, ∀ a ∈ step, a.isData = true → RAMWindow a.span.1 a.span.2)
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m s) :
    ∃ events actual, OpSchedule polyInstruction Op.width Op.step Op.accesses unchangedMemory 0
        m s events actual (execute (feedWords 8) s) ∧
      StateAgrees actual (execute (feedWords 8) s) ∧ SystemRegistersAgree m actual ∧
      ∀ i : Fin 8,
        (execute (feedWords 8) s).mem.read64 (digestPointer s + BitVec.ofNat 64 (8 * i.val)) =
          ((inputHash s).addWords (workingState s)).words.get i := by
  obtain ⟨events, replay⟩ := fragment_replay feedForward_checked (by simp) image exec grants
  let scheduled := Crypto.SHA512Block.RISCV64.Replay.unchangedMemory replay 0
  have facts := scheduled.placement image placement (fun _ _ => trivial)
    (fun _ _ h => h) (window events replay)
  obtain ⟨actual, run, related, preserved⟩ := feedForward_scheduled_sail scheduled facts board view
  exact ⟨events, actual, run, related, preserved, feedForward_reference s⟩

theorem feedForward_borrowed_decode (machine : Machine) (i : Nat) (profile : DecodeProfile machine)
    (inside : i < feedForwardImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk feedForwardImage machine i := by
  apply sha512feedforwardDecodeAtStarts machine profile i
  have starts : (List.range feedForwardImage.length) = checkedSHA512FeedForwardStarts :=
    Option.some.inj sha512feedforwardDecodeStartsComplete
  rw [← starts]
  exact List.mem_range.mpr inside

set_option maxRecDepth 8192 in
theorem feedForward_borrowed {scope : Crypto.Baseline.BorrowScope} (s : CPU) 
    (place : SegmentAccess feedForwardImage (feedWords 8) s (execute (feedWords 8) s)) : ScopedSeedPhase scope s (execute (feedWords 8) s) := by
  obtain ⟨events, path⟩ := fragment_replay feedForward_checked (by simp) place.imageBytes place.executable place.grants
  exact ScopedSeedPhase.replay place path feedForward_scalar feedForward_borrowed_decode

end Crypto.SHA512Block.RISCV64
