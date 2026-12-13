import Proofs.BlsFp6MulVStandard.ARMChild
import Proofs.BlsFp6MulVStandard.ARMReturn
import Proofs.AES128CTR.ARM64Registers

namespace Crypto.BlsFp6MulVStandard.ARM64

open Image
open Crypto.X25519.Add (Word)
open Crypto.ARM64.Imported (InstructionObservation runDecoded instructionObservation loaded_fetch_of_fetch)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (callerLeave run_append Replay checkStraightLine checkStraightLine_permitted
  fragment_replay localInstruction routineImage)
open Crypto.BlsFp6MulV.ARM64 (Phase highArgs middleArgs lowArgs copy)
open Crypto.BlsFp2MulNrStandard.ARM64 (Segment program Routes)

def suffix : List Arm64.Instr := highArgs ++ copy ++ middleArgs ++ copy ++ lowArgs ++ copy ++ callerLeave 96

def wrapper := routineImage arm64Instructions

inductive SegmentId
  | wrapper
  | fp2 (child : Segment)

def family (base : Word) : SegmentId → Arm64.Program
  | .wrapper => wrapper base
  | .fp2 id => program (base + BitVec.ofInt 64 arm64CalleeDelta) id

abbrev Path (base : Word) := LinkedExecution (family base)

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

theorem checked_parts :
    checkStraightLine wrapper 0 prepare = true ∧
    checkStraightLine wrapper 52 suffix = true := by decide +kernel

theorem exact_branch :
    Crypto.Poly1305.ARM64.decodeAt wrapper 48 = some branch := by decide +kernel

theorem joined_suffix (t : Arm64.State) : runDecoded suffix t = complete t := by
  simp only [suffix, complete, afterCopy, afterMiddle, afterHigh, Phase.run, Phase.setup, run_append]

attribute [local irreducible] childFinish childEntry childInvocation arguments complete

private theorem caller_branch {base : Word} {t : Arm64.State}
    (pc : t.pc = base + 48#64) (loaded : (wrapper base).CodeLoaded t.mem) (live : t.status = .Running) :
    Path base t [instructionObservation branch t] (runDecoded [branch] t) := by
  have atSite : (t.pc - base).toNat = 48 := by rw [pc, Crypto.ARM64.Imported.address_delta]; rfl
  have site : (wrapper base).fetch t.pc = some branch := by
    change (((wrapper base).readWordOff (t.pc - base).toNat).bind Arm64.decode) = _
    rw [atSite]
    exact exact_branch
  have fetched := loaded_fetch_of_fetch loaded site
  have next : (Crypto.ChaCha20.ARM64.execute branch t).status = .Running := by
    rw [branch, Crypto.Poly1305.ARM64.call_state]
    exact live
  exact LinkedExecution.step (imageAt := family base) (routine := SegmentId.wrapper) (.call _) live site fetched (.nil _ next)

private theorem child_path {s t : Arm64.State} {base : Word} {trace : List InstructionObservation}
    (h : LinkedExecution (program (base + BitVec.ofInt 64 arm64CalleeDelta)) s trace t) :
    Path base s trace t := by
  induction h with
  | nil s live => exact .nil s live
  | @step before after op routine suffix ok live site fetched _ ih =>
    exact LinkedExecution.step (imageAt := family base) (routine := SegmentId.fp2 routine) ok live site fetched ih

structure Serial (s : Arm64.State) (i : Invocation s) (head tail : List InstructionObservation)
    (child : Routes (childInvocation s i)) : Prop where
  before : Replay (wrapper s.pc) s prepare head (arguments s)
  inside : Path s.pc (childEntry s) child.observations (childFinish s)
  after : Replay (wrapper s.pc) (childFinish s) suffix tail (complete (childFinish s))
  full : Path s.pc s
    (head ++ [instructionObservation branch (arguments s)] ++ child.observations ++ tail)
    (complete (childFinish s))
  childState : ChildState s (childFinish s)
  returnedZero : (complete (childFinish s)).readReg64 .x0 = 0#64
  rotated : Rotation s (childFinish s)
  abi : ABI s (childFinish s)
  wordResult : Crypto.BlsFp6Neg.readFp6 (complete (childFinish s)).mem (output s) =
     Crypto.BlsFp6MulV.rotate (Crypto.BlsFp6Neg.readFp6 s.mem (input s))

theorem serial (s : Arm64.State) (i : Invocation s) (loaded : (wrapper s.pc).CodeLoaded s.mem) :
    ∃ head tail child, Serial s i head tail child := by
  have pre := prepared_boundary s i.boundary
  have wake := pre.live.trans i.boundary.status
  have startPC : s.pc = s.pc + BitVec.ofNat 64 0 := by simp
  obtain ⟨head, start⟩ := fragment_replay checked_parts.1 startPC loaded (by rw [← arguments]; exact wake)
  rw [← arguments] at start
  have entryPath : Path s.pc s head (arguments s) :=
    replay_linked (imageAt := family s.pc) (routine := SegmentId.wrapper) start (checkStraightLine_permitted checked_parts.1)
  have gate := caller_branch pre.cursor (entryPath.keeps_code loaded) wake
  obtain ⟨child, body, effect, zero⟩ := child_effect s i
  have inside : Path s.pc (childEntry s) child.observations (childFinish s) := child_path body
  have gateToChild : Path s.pc (arguments s) [instructionObservation branch (arguments s)] (childEntry s) := by
    rw [childEntry]
    exact gate
  have upto := (entryPath.append gateToChild).append inside
  have decoded := rotation_effect s i.boundary _ effect
  have abi := returns s i.boundary _ effect decoded
  obtain ⟨tail, last⟩ := fragment_replay checked_parts.2 effect.returns (upto.keeps_code loaded)
    ((joined_suffix _).symm ▸ abi.running)
  rw [joined_suffix] at last
  have suffixPath : Path s.pc (childFinish s) tail (complete (childFinish s)) :=
    replay_linked (imageAt := family s.pc) (routine := SegmentId.wrapper) last (checkStraightLine_permitted checked_parts.2)
  refine ⟨head, tail, child, start, inside, last, upto.append suffixPath, effect, ?_, decoded, abi,
    by rw [abi.memory]; exact rotated_words s i.boundary _ effect decoded⟩
  rw [← joined_suffix]
  exact ((Crypto.AES128CTR.ARM64.decoded_register_frame (fun g => g == 0) suffix (childFinish s)
    (by decide +kernel)).regs 0#5 (by decide)).trans zero

end Crypto.BlsFp6MulVStandard.ARM64
