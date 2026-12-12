import Models.BlsKeyValidateImage
import Proofs.BlsKeyValidatePoint.ARMImage

set_option maxRecDepth 12500
set_option maxHeartbeats 3000000

namespace Crypto.BlsKeyValidate.ARM64

open Arm64 (State Instr)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (addImm routineImage decodeAt checkStraightLine fragment_replay
  checkStraightLine_permitted callerEnter callerLeave)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.X25519.Mul.ARM64 (mov)
open Crypto.BlsKeyValidate.Image

abbrev Address := BitVec 64

def pointBase (base : Address) : Address := base + BitVec.ofInt 64 arm64PointDelta

abbrev ImageKind := Unit ⊕ BlsKeyValidatePoint.ARM64.ImageKind

def wrapper := routineImage arm64Instructions

def imageAt (base : Address) : ImageKind → Arm64.Program
  | .inl _ => wrapper base
  | .inr part => BlsKeyValidatePoint.ARM64.imageAt (pointBase base) part

def capture : List Instr := callerEnter 144 ++ [mov .x20 .x1, addImm .x1 .sp 0]

def pointCall : Instr := .bl (BitVec.ofInt 64 (arm64PointDelta - 40))

def publish : List Instr :=
  [.addSubImm .W64 .SUBS .xzr .x0 0 false,
   .condSelect .W64 .CSINC .x9 .xzr .xzr .NE,
   .str .W64 .x9 (.Offset .x20 0),
   .moveWide .W64 .MOVZ .x0 0 0]

def finish : List Instr := publish ++ callerLeave 144

theorem fragments :
    checkStraightLine wrapper 0 capture = true ∧
    decodeAt wrapper 40 = some pointCall ∧
    checkStraightLine wrapper 44 finish = true := by
  decide +kernel

theorem embed_point {base : Address} {s t : State} {events : List InstructionObservation}
    (run : LinkedExecution (BlsKeyValidatePoint.ARM64.imageAt (pointBase base)) s events t) :
    LinkedExecution (imageAt base) s events t := by
  induction run with
  | nil s live => exact .nil s live
  | @step s out op part trace permit live atPC loaded rest next =>
    have same : imageAt base (.inr part) = BlsKeyValidatePoint.ARM64.imageAt (pointBase base) part := rfl
    exact .step (routine := .inr part) permit live
      (by rw [same]; exact atPC) (by rw [same]; exact loaded) next

theorem segment {base : Address} {s : State} {off : Nat} {ops : List Instr}
    (decoded : checkStraightLine wrapper off ops = true)
    (pc : s.pc = base + BitVec.ofNat 64 off)
    (loaded : (imageAt base (.inl ())).CodeLoaded s.mem)
    (live : (runDecoded ops s).status = .Running) :
    LinkedExecution (imageAt base) s (decodedEvents ops s) (runDecoded ops s) := by
  obtain ⟨events, native⟩ := fragment_replay decoded pc loaded live
  exact native.decoded_events ▸ replay_linked (imageAt := imageAt base) (routine := (.inl ())) native
    (checkStraightLine_permitted decoded)

theorem branch {base : Address} {s : State} {off : Nat} {op : Instr}
    (decoded : decodeAt wrapper off = some op)
    (allowed : Crypto.ARM64.Linked.Operation op)
    (pc : s.pc = base + BitVec.ofNat 64 off)
    (fits : off < 2^64)
    (loaded : (imageAt base (.inl ())).CodeLoaded s.mem)
    (live : s.status = .Running)
    (nextLive : (execute op s).status = .Running) :
    LinkedExecution (imageAt base) s [instructionObservation op s] (execute op s) := by
  have offset : (s.pc - base).toNat = off := by
    rw [pc, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  have declared : (imageAt base (.inl ())).fetch s.pc = some op := by
    change (((imageAt base (.inl ())).readWordOff (s.pc - base).toNat).bind Arm64.decode) = _
    rw [offset]
    exact decoded
  exact .step (routine := (.inl ())) allowed live declared (loaded_fetch_of_fetch loaded declared)
    (.nil _ nextLive)

end Crypto.BlsKeyValidate.ARM64
