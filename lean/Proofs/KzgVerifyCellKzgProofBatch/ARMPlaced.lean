import Proofs.KzgBatchImages.ARMCellCalls

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000
namespace Crypto.Kzg.BatchImages.CellRoutine.ARM64.Placed

open Arm64 Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine checkStraightLine_permitted fragment_replay routineImage)
open Calls (program)

private theorem flatten (xs : List (Array UInt8)) (acc : Array UInt8) :
    (xs.foldl (· ++ ·) acc).toList.map UInt8.toBitVec =
    acc.toList.map UInt8.toBitVec ++ xs.flatMap (fun chunk => chunk.toList.map UInt8.toBitVec) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons, ih]; simp

theorem placed_image (p : CellRoutine) :
    program p = routineImage (Calls.bytes p) := by
  funext base
  unfold Calls.program routineImage Crypto.HMACSHA256.ARM64.programAt
  dsimp only
  rw [flatten]
  rfl

theorem sequence {p : CellRoutine} {base : BitVec 64} {instructions : List Instr} {start : Nat}
    {s : State} (ok : checkStraightLine (program p) start instructions = true)
    (pc : s.pc = base + BitVec.ofNat 64 start)
    (loaded : (program p base).CodeLoaded s.mem)
    (live : (runDecoded instructions s).status = .Running) :
    LinkedExecution (fun _ : Unit => program p base) s (decodedEvents instructions s)
      (runDecoded instructions s) := by
  rw [placed_image] at ok loaded ⊢
  obtain ⟨log,path⟩ := fragment_replay ok pc loaded live
  have events : ∀ {image : Arm64.Program} {t u : State} {xs : List Instr} {ev : List InstructionObservation},
      Crypto.Poly1305.ARM64.Replay image t xs ev u → ev = decodedEvents xs t := by
    intro image t u xs ev run
    induction run with
    | nil => rfl
    | step _ _ _ _ ih => rw [decodedEvents, ih]; rfl
  rw [← events path]
  exact replay_linked (routine := ()) path (checkStraightLine_permitted ok)

#print axioms sequence
end Crypto.Kzg.BatchImages.CellRoutine.ARM64.Placed
