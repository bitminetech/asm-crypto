import Proofs.KzgCellChallenge.ARMCommitLoop
import Proofs.ARM64.LinkedExecution
import Proofs.KzgChallenge.ARMFragments

namespace Crypto.Kzg.CellChallenge.ARM64

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Kzg.Challenge.ARM64 (replay_observes)
open Arm64 (Instr State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.HMACSHA256.ARM64 (saveCode programAt)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine fragment_replay routineImage localInstruction
  checkStraightLine_permitted run_append)

def chunks (image : Image) : List (Array UInt8) :=
  (List.range 87).map fun i => image.linked.code.data.extract (4 * i) (4 * i + 4)

theorem chunk_code (image : Image) (base : Word) :
    routineImage (chunks image) base = text image base .wrapper := by
  have bytes : (routineImage (chunks image) 0#64).code = (text image 0#64 .wrapper).code := by
    cases image <;> decide +kernel
  change { Arm64.Program.ofSvc Arm64.noSyscalls with
    base := base, code := (routineImage (chunks image) 0#64).code } =
    { Arm64.Program.ofSvc Arm64.noSyscalls with base := base, code := (text image 0#64 .wrapper).code }
  exact congrArg (fun code => { Arm64.Program.ofSvc Arm64.noSyscalls with base := base, code := code }) bytes

def prepare := saveCode 96#64 ++ metadata ++ domain

inductive CommitFragment
  | setup | guard | body

def CommitFragment.offset : CommitFragment → Nat
  | .setup => 0
  | .guard => 128
  | .body => 136

def CommitFragment.ops : CommitFragment → List Instr
  | .setup => prepare
  | .guard => test .commitments
  | .body => commitmentBody

theorem commit_checked (image : Image) (f : CommitFragment) :
    checkStraightLine (routineImage (chunks image)) f.offset f.ops = true := by
  cases image <;> cases f <;> decide +kernel

theorem commit_replay (image : Image) (base : Word) (f : CommitFragment) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 f.offset)
    (loaded : (text image base .wrapper).CodeLoaded s.mem)
    (running : (runDecoded f.ops s).status = .Running) :
    ∃ events, LinkedExecution (text image base) s events (runDecoded f.ops s) ∧
      (text image base .wrapper).CodeLoaded (runDecoded f.ops s).mem ∧ events = decodedEvents f.ops s := by
  have checked := commit_checked image f
  have code : (routineImage (chunks image) base).CodeLoaded s.mem := by
    rw [chunk_code]; exact loaded
  obtain ⟨events, path⟩ := fragment_replay checked pc code running
  rw [chunk_code] at path
  have allowed := checkStraightLine_permitted checked
  exact ⟨events, replay_linked (routine := Routine.wrapper) path allowed, path.keeps_code allowed loaded, replay_observes path⟩

theorem commitment_guard {image : Image} {base : Word} {c : Invocation image base}
    {i : Nat} {s : State} (loop : CommitmentLoop c i s) (within : i < c.args.commitments.size) :
    (runDecoded (test .commitments) s).pc = base + 136#64 := by
  have bound := c.args.extent_lt c.geometry.shaLength
  change 72 + 48 * c.args.commitments.size + 2112 * c.args.entries.size < 2 ^ 64 at bound
  have mFit : c.args.commitments.size < 2 ^ 64 := by omega
  have iFit : i < 2 ^ 64 := by omega
  rw [(loop_test .commitments s).1]
  simp only [Loop.limit, loop.limit, loop.index, BitVec.toNat_ofNat, Nat.mod_eq_of_lt mFit,
    Nat.mod_eq_of_lt iFit, if_neg (by omega : ¬c.args.commitments.size ≤ i), loop.pc]
  bv_omega

def commitmentLoopEvents (s : State) : Nat → List InstructionObservation
  | 0 => []
  | n + 1 =>
    let prev := commitmentTurns n s
    commitmentLoopEvents s n ++ decodedEvents (test .commitments) prev ++
      decodedEvents commitmentBody (runDecoded (test .commitments) prev)

theorem commitments_path {image : Image} {base : Word} (c : Invocation image base)
    (passes : Nat) (within : passes ≤ c.args.commitments.size) :
    let out := commitmentTurns passes (runDecoded prepare c.cpu)
    ∃ events, LinkedExecution (text image base) c.cpu events out ∧
      CommitmentLoop c passes out ∧ (text image base .wrapper).CodeLoaded out.mem ∧
      events = decodedEvents prepare c.cpu ++ commitmentLoopEvents (runDecoded prepare c.cpu) passes := by
  have first : WorkspaceStart c (runDecoded prepare c.cpu) := prep_serial c
  induction passes with
  | zero =>
      obtain ⟨events, path, loaded, measured⟩ := commit_replay image base .setup c.cpu
        (by simpa [CommitFragment.offset] using c.pc) (c.load .wrapper) first.running
      exact ⟨events, path, commitments_start first, loaded, by simpa [CommitFragment.ops, commitmentLoopEvents] using measured⟩
  | succ n ih =>
      obtain ⟨events, path, loop, loaded, counted⟩ := ih (by omega)
      let mid := commitmentTurns n (runDecoded prepare c.cpu)
      have guard := loop_test .commitments mid
      obtain ⟨testEvents, testPath, testLoaded, testMeasured⟩ := commit_replay image base .guard mid
        loop.pc loaded (guard.2.2.2.2.trans loop.running)
      have next := commitments_step loop (by omega)
      obtain ⟨commitEvents, commitPath, commitLoaded, commitMeasured⟩ := commit_replay image base .body
        (runDecoded (test .commitments) mid) (commitment_guard loop (by omega)) testLoaded next.running
      refine ⟨events ++ testEvents ++ commitEvents, (path.append testPath).append commitPath,
        next, commitLoaded, ?_⟩
      simp only [counted, testMeasured, commitMeasured, CommitFragment.ops, commitmentLoopEvents, ← List.append_assoc] <;> rfl

theorem commitments_complete {image : Image} {base : Word} (c : Invocation image base) :
    let loop := commitmentTurns c.args.commitments.size (runDecoded prepare c.cpu)
    let out := runDecoded (test .commitments) loop
    ∃ events, LinkedExecution (text image base) c.cpu events out ∧ out.pc = base + 180#64 ∧
      CommitmentLoop c c.args.commitments.size loop ∧ out.mem = loop.mem ∧ out.regs = loop.regs ∧
      out.sp = loop.sp ∧ out.status = .Running ∧ (text image base .wrapper).CodeLoaded out.mem ∧
      events = decodedEvents prepare c.cpu ++ commitmentLoopEvents (runDecoded prepare c.cpu) c.args.commitments.size ++
        decodedEvents (test .commitments) loop := by
  obtain ⟨events, loops, kept, loaded, counted⟩ := commitments_path c c.args.commitments.size (by omega)
  obtain ⟨pc, mem, regs, sp, live⟩ := commitments_exit kept
  have awake := live.trans kept.running
  obtain ⟨tail, stop, checked, measured⟩ := commit_replay image base .guard _ kept.pc loaded awake
  exact ⟨events ++ tail, loops.append stop, pc, kept, mem, regs, sp, awake, checked, by rw [counted, measured]; rfl⟩

end Crypto.Kzg.CellChallenge.ARM64
