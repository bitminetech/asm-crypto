import Models.KzgValidateG1Image
import Proofs.BlsKeyValidatePoint.ARMImage

set_option maxRecDepth 12500
set_option maxHeartbeats 3000000

namespace Crypto.KzgValidateG1.ARM64

open Arm64 (State Instr)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (addImm routineImage decodeAt checkStraightLine fragment_replay
  checkStraightLine_permitted callerEnter callerLeave)
open Crypto.HMACSHA256.ARM64 (decodedEvents saveCode restoreCode)
open Crypto.X25519.Mul.ARM64 (mov)
open Crypto.KzgValidateG1.Image

abbrev Address := BitVec 64

def pointBase (base : Address) : Address := base + BitVec.ofInt 64 arm64PointDelta

abbrev ImageKind := Unit ⊕ BlsKeyValidatePoint.ARM64.ImageKind

def wrapper := routineImage arm64Instructions

def imageAt (base : Address) : ImageKind → Arm64.Program
  | .inl _ => wrapper base
  | .inr part => BlsKeyValidatePoint.ARM64.imageAt (pointBase base) part

def capture : List Instr := saveCode 96#64 ++ [mov .x19 .x0, mov .x20 .x1]

def foldWord : Instr := .logicalShift .W64 .ORR .x9 .x9 .x10 .LSL 0

def scan : List Instr :=
  [.ldr .W32 .B8 false .x9 (.Offset .x19 0), .logicalImm .W64 .EOR .x9 .x9 0xc0#64,
   .ldr .W32 .B8 false .x10 (.Offset .x19 1), foldWord,
   .ldr .W32 .H16 false .x10 (.UnscaledOffset .x19 2), foldWord,
   .ldr .W32 .W32 false .x10 (.UnscaledOffset .x19 4), foldWord,
   addImm .x11 .x19 8] ++
  (List.replicate 5 [.ldr .W64 .X64 false .x10 (.PostIndex .x11 8), foldWord]).flatten

def dispatch : Instr := .cbz .W64 true .x9 124

def pointArgs : List Instr := [mov .x0 .x19, mov .x1 .x20]

def pointCall : Instr := .bl (BitVec.ofInt 64 (arm64PointDelta - 244))

def copyOne (offset : Nat) (d : BitVec 12) : List Instr :=
  [.adr false .x11 (BitVec.ofInt 64 (arm64OneDelta - 56 - Int.ofNat offset)),
   addImm .x11 .x11 56, addImm .x12 .x20 d] ++
  (List.replicate 3 [.ldp .W64 false .x9 .x10 (.PostIndex .x11 16),
    .stp .W64 .x9 .x10 (.PostIndex .x12 16)]).flatten

def infinity : List Instr :=
  copyOne 116 0 ++ copyOne 152 48 ++
    [addImm .x12 .x20 96] ++ List.replicate 3 (.stp .W64 .xzr .xzr (.PostIndex .x12 16)) ++
    [.moveWide .W64 .MOVZ .x0 0 0]

def finish : List Instr := restoreCode 96#64

theorem fragments :
    checkStraightLine wrapper 0 capture = true ∧
    checkStraightLine wrapper 36 scan = true ∧
    decodeAt wrapper 112 = some dispatch ∧
    checkStraightLine wrapper 116 infinity = true ∧
    checkStraightLine wrapper 208 finish = true ∧
    checkStraightLine wrapper 236 pointArgs = true ∧
    decodeAt wrapper 244 = some pointCall ∧
    checkStraightLine wrapper 248 finish = true := by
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

end Crypto.KzgValidateG1.ARM64
