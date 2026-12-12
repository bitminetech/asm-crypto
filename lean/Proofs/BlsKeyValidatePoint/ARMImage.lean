import Models.BlsKeyValidatePointImage
import Proofs.BlsG1Uncompress.ARMOutput
import Proofs.BlsG1InSubgroup.ARMWrapperFrame
import Proofs.BlsFp2Sqrt.ARMBranch

set_option maxRecDepth 12500
set_option maxHeartbeats 3000000

namespace Crypto.BlsKeyValidatePoint.ARM64

open Arm64 (State Instr)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (addImm routineImage decodeAt checkStraightLine fragment_replay
  checkStraightLine_permitted callerEnter callerLeave)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.X25519.Mul.ARM64 (mov)
open Crypto.BlsKeyValidatePoint.Image
open Crypto.BlsFp2Sqrt.ARM64 (compare_branch_state compare_branch_pure)

abbrev Address := BitVec 64

def parserBase (base : Address) : Address := base + BitVec.ofInt 64 arm64UncompressDelta

def subgroupBase (base : Address) : Address := base + BitVec.ofInt 64 arm64SubgroupDelta

inductive ImageKind where
  | wrapper
  | parser (part : BlsG1Uncompress.ARM64.Image)
  | subgroup (part : BlsG1InSubgroup.ARM64.ImageKind)

def wrapper := routineImage arm64Instructions

def imageAt (base : Address) : ImageKind → Arm64.Program
  | .wrapper => wrapper base
  | .parser part => BlsG1Uncompress.ARM64.imageAt (parserBase base) part
  | .subgroup part => BlsG1InSubgroup.ARM64.wrapperImageAt (subgroupBase base) part

def capture : List Instr :=
  callerEnter 160 ++ [mov .x19 .x0, mov .x20 .x1, addImm .x1 .sp 0]

def subgroupArgs : List Instr := [addImm .x0 .sp 0, addImm .x1 .sp 144]

def predicateLoad : List Instr := [.ldr .W64 .X64 false .x9 (.Offset .sp 144)]

def finish (value : BitVec 16) : List Instr :=
  .moveWide .W64 .MOVZ .x0 value 0 :: callerLeave 160

def parserCall : Instr := .bl (BitVec.ofInt 64 (arm64UncompressDelta - 44))

def subgroupCall : Instr := .bl (BitVec.ofInt 64 (arm64SubgroupDelta - 112))

def parserBranch : Instr := .cbz .W64 true .x0 192

def subgroupBranch : Instr := .cbz .W64 false .x9 120

theorem fragments :
    checkStraightLine wrapper 0 capture = true ∧
    decodeAt wrapper 44 = some parserCall ∧
    decodeAt wrapper 48 = some parserBranch ∧
    checkStraightLine wrapper 104 subgroupArgs = true ∧
    decodeAt wrapper 112 = some subgroupCall ∧
    checkStraightLine wrapper 116 predicateLoad = true ∧
    decodeAt wrapper 120 = some subgroupBranch ∧
    checkStraightLine wrapper 124 BlsG1Uncompress.ARM64.pointCopy = true ∧
    checkStraightLine wrapper 204 (finish 0) = true ∧
    checkStraightLine wrapper 240 (finish 5) = true := by
  decide +kernel

private theorem embed {α : Type} {base : Address} {child : α → Arm64.Program}
    (tag : α → ImageKind) (agrees : ∀ part, imageAt base (tag part) = child part)
    {s t : State} {events : List InstructionObservation}
    (run : LinkedExecution child s events t) :
    LinkedExecution (imageAt base) s events t := by
  induction run with
  | nil s live => exact .nil s live
  | @step s out op part trace permit live atPC loaded rest next =>
    exact .step (routine := tag part) permit live
      (by rw [agrees]; exact atPC) (by rw [agrees]; exact loaded) next

theorem embed_parser {base : Address} {s t : State} {events : List InstructionObservation}
    (run : LinkedExecution (BlsG1Uncompress.ARM64.imageAt (parserBase base)) s events t) :
    LinkedExecution (imageAt base) s events t :=
  embed .parser (fun _ => rfl) run

theorem embed_subgroup {base : Address} {s t : State} {events : List InstructionObservation}
    (run : LinkedExecution (BlsG1InSubgroup.ARM64.wrapperImageAt (subgroupBase base)) s events t) :
    LinkedExecution (imageAt base) s events t :=
  embed .subgroup (fun _ => rfl) run

theorem segment {base : Address} {s : State} {off : Nat} {ops : List Instr}
    (decoded : checkStraightLine wrapper off ops = true)
    (pc : s.pc = base + BitVec.ofNat 64 off)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem)
    (live : (runDecoded ops s).status = .Running) :
    LinkedExecution (imageAt base) s (decodedEvents ops s) (runDecoded ops s) := by
  obtain ⟨events, native⟩ := fragment_replay decoded pc loaded live
  exact native.decoded_events ▸ replay_linked (imageAt := imageAt base) (routine := .wrapper) native
    (checkStraightLine_permitted decoded)

theorem branch {base : Address} {s : State} {off : Nat} {op : Instr}
    (decoded : decodeAt wrapper off = some op)
    (allowed : Crypto.ARM64.Linked.Operation op)
    (pc : s.pc = base + BitVec.ofNat 64 off)
    (fits : off < 2^64)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem)
    (live : s.status = .Running)
    (nextLive : (execute op s).status = .Running) :
    LinkedExecution (imageAt base) s [instructionObservation op s] (execute op s) := by
  have offset : (s.pc - base).toNat = off := by
    rw [pc, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  have declared : (imageAt base .wrapper).fetch s.pc = some op := by
    change (((imageAt base .wrapper).readWordOff (s.pc - base).toNat).bind Arm64.decode) = _
    rw [offset]
    exact decoded
  exact .step (routine := .wrapper) allowed live declared (loaded_fetch_of_fetch loaded declared)
    (.nil _ nextLive)

end Crypto.BlsKeyValidatePoint.ARM64
