import Proofs.KzgCellChallenge.ARMReject
import Proofs.KzgCellChallenge.ARMCommitReplay

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

namespace Crypto.Kzg.CellChallenge.ARM64.Qualified

open Arm64 (State Instr)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.HMACSHA256.ARM64 (decodedEvents saveCode restoreCode enter_code frameMem)
open Crypto.Poly1305.ARM64 (routineImage checkStraightLine fragment_replay checkStraightLine_permitted)
open Crypto.Kzg.Challenge.ARM64 (replay_observes)

def entryChunks (image : Image) : List (Array UInt8) :=
  [image.artifact.instructions]

theorem entry_code (image : Image) (base : Word) :
    routineImage (entryChunks image) (base - 64#64) = text image base .entry := by
  simp only [routineImage, entryChunks, List.foldl_cons, List.foldl_nil, Array.empty_append]
  rfl

inductive Piece where
  | save | gate | short | exit

def Piece.offset : Piece → Nat
  | .save => 0
  | .gate => 28
  | .short => 84
  | .exit => 384

def Piece.ops : Piece → List Instr
  | .save => saveCode 96#64
  | .gate => checkOps
  | .short => shortOps
  | .exit => restoreCode 96#64

theorem exact_piece (image : Image) (piece : Piece) :
    checkStraightLine (routineImage (entryChunks image)) piece.offset piece.ops = true := by
  cases image <;> cases piece <;> decide +kernel

theorem run_piece {image : Image} {base : Word} (piece : Piece) (s : State)
    (pc : s.pc = base - 64#64 + BitVec.ofNat 64 piece.offset)
    (loaded : (text image base .entry).CodeLoaded s.mem)
    (live : (runDecoded piece.ops s).status = .Running) :
    LinkedExecution (text image base) s (decodedEvents piece.ops s) (runDecoded piece.ops s) := by
  have code : (routineImage (entryChunks image) (base - 64#64)).CodeLoaded s.mem := by
    rw [entry_code]; exact loaded
  have exactOps := exact_piece image piece
  obtain ⟨trace, run⟩ := fragment_replay exactOps pc code live
  rw [entry_code] at run
  rw [← replay_observes run]
  exact replay_linked (routine := Routine.entry) run (checkStraightLine_permitted exactOps)

def checked (s : State) := runDecoded checkOps (framed s)

def initialEvents (s : State) := decodedEvents (saveCode 96#64) s ++ decodedEvents checkOps (framed s)

theorem after_check (s : State) (h : EntryGrants s) :
    let t := checked s
    t.pc = (if (required s).toNat ≤ (s.mem.read64 (s.readReg64 .x1)).toNat
      then s.pc + 92#64 else s.pc + 84#64) ∧
    t.readReg64 .x0 = s.readReg64 .x2 ∧ t.readReg64 .x1 = s.readReg64 .x0 ∧
    t.readReg64 .x2 = s.readReg64 .x1 + 8#64 ∧ t.sp = s.sp - 96#64 ∧
    t.mem = frameMem s 96#64 ∧ t.status = s.status := by
  have m := frame_words s h (p := s.readReg64 .x0) (by simp)
  have n := frame_words s h (p := s.readReg64 .x0 + 16#64) (by simp)
  have cap := frame_words s h (p := s.readReg64 .x1) (by simp)
  have guard := guard_effect (framed s) m.1 n.1 cap.1
  refine ⟨guard.pc.trans ?_, guard.result, guard.request, guard.work, guard.stack, guard.memory, guard.live⟩
  change (if (scratchWord ((frameMem s 96#64).read64 (s.readReg64 .x0))
      ((frameMem s 96#64).read64 (s.readReg64 .x0 + 16#64))).toNat ≤
      ((frameMem s 96#64).read64 (s.readReg64 .x1)).toNat
      then s.pc + 28#64 + 64#64 else s.pc + 28#64 + 56#64) = _
  rw [m.2, n.2, cap.2, BitVec.add_assoc, BitVec.add_assoc]
  rfl

theorem run_gate {image : Image} {base : Word} (s : State) (h : EntryGrants s)
    (pc : s.pc = base - 64#64) (live : s.status = .Running)
    (loaded : (text image base .entry).CodeLoaded s.mem) :
    LinkedExecution (text image base) s (initialEvents s) (checked s) := by
  have save : runDecoded Piece.save.ops s = framed s :=
    enter_code s _ h.aligned h.frameAligned h.frameWrite
  have active : (runDecoded Piece.save.ops s).status = .Running := by rw [save]; exact live
  have p := run_piece .save s (by simpa [Piece.offset] using pc) loaded active
  rw [save] at p
  have pos : (framed s).pc = base - 64#64 + BitVec.ofNat 64 Piece.gate.offset :=
    congrArg (· + 28#64) pc
  exact p.append (run_piece .gate _ pos (p.keeps_code loaded) ((after_check s h).2.2.2.2.2.2.trans live))

#print axioms run_gate
end Crypto.Kzg.CellChallenge.ARM64.Qualified
