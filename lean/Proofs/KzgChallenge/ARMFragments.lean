import Proofs.KzgChallenge.ARMSha
import Proofs.HMACSHA256.ARM64StraightTrace

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Crypto.Kzg.Challenge.ARM64

open Arm64 (Instr State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.HMACSHA256.ARM64 (saveCode restoreCode)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine fragment_replay routineImage localInstruction)

def chunks (image : Image) : List (Array UInt8) :=
  (List.range 58).map fun i => image.linked.code.data.extract (4 * i) (4 * i + 4)

theorem chunk_code (image : Image) (base : BitVec 64) :
    routineImage (chunks image) base = codeAt image.linked base := by
  have each : (routineImage (chunks image) 0#64).code = (codeAt image.linked 0#64).code := by
    cases image <;> decide +kernel
  change { Arm64.Program.ofSvc Arm64.noSyscalls with
    base := base, code := (routineImage (chunks image) 0#64).code } = _
  rw [each]
  rfl

inductive Fragment where
  | enter | capacity | entry | blobTail | digestArgs | leaveSuccess | exit

def Fragment.offset : Fragment → Nat
  | .enter => 0
  | .capacity => 28
  | .entry => 48
  | .blobTail => 140
  | .digestArgs => 180
  | .leaveSuccess => 196
  | .exit => 204

def Fragment.instructions : Fragment → List Instr
  | .enter => saveCode 96#64
  | .capacity => Qualified.checkOps
  | .entry => header
  | .blobTail => copyCommitment ++ callArguments .x22
  | .digestArgs => callArguments .x19
  | .leaveSuccess => [.b 8#64]
  | .exit => restoreCode 96#64

set_option maxHeartbeats 5000000 in
theorem fragment_checked (image : Image) (f : Fragment) :
    checkStraightLine (routineImage (chunks image)) f.offset f.instructions = true := by
  cases image <;> cases f <;> decide +kernel

theorem replay_observes {image : Arm64.Program} {ops : List Arm64.Instr} {s out : State}
    {events : List InstructionObservation} (path : Replay image s ops events out) :
    events = Crypto.HMACSHA256.ARM64.decodedEvents ops s := by
  induction path with
  | nil => rfl
  | step _ _ _ _ ih =>
    rw [Crypto.HMACSHA256.ARM64.decodedEvents, ih]
    rfl

theorem fragment_observed (image : Image) (base : BitVec 64) (f : Fragment) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 f.offset)
    (loaded : (codeAt image.linked base).CodeLoaded s.mem)
    (running : (runDecoded f.instructions s).status = .Running) :
    LinkedExecution (text image base) s (Crypto.HMACSHA256.ARM64.decodedEvents f.instructions s)
      (runDecoded f.instructions s) := by
  have original : (routineImage (chunks image) base).CodeLoaded s.mem := by
    rw [chunk_code]; exact loaded
  have checked := fragment_checked image f
  obtain ⟨trace, run⟩ := fragment_replay checked pc original running
  have concrete : Replay (text image base .wrapper) s f.instructions trace (runDecoded f.instructions s) := by
    rw [chunk_code image base] at run
    exact run
  rw [← replay_observes concrete]
  exact replay_linked (routine := Routine.wrapper) concrete
    (Crypto.Poly1305.ARM64.checkStraightLine_permitted checked)

theorem fragment_fetched (image : Image) (base : BitVec 64) (f : Fragment) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 f.offset)
    (loaded : (codeAt image.linked base).CodeLoaded s.mem)
    (running : (runDecoded f.instructions s).status = .Running) :
    ∃ trace, LinkedExecution (text image base) s trace (runDecoded f.instructions s) ∧
      trace.length = f.instructions.length := by
  have original : (routineImage (chunks image) base).CodeLoaded s.mem := by
    rw [chunk_code]; exact loaded
  have checked := fragment_checked image f
  obtain ⟨trace, run⟩ := fragment_replay checked pc original running
  have concrete : Replay (text image base .wrapper) s f.instructions trace (runDecoded f.instructions s) := by
    rw [chunk_code image base] at run
    exact run
  exact ⟨trace, replay_linked (routine := Routine.wrapper) concrete
    (Crypto.Poly1305.ARM64.checkStraightLine_permitted checked), run.event_count⟩

inductive CallSite where
  | hash | digest

def CallSite.offset : CallSite → Nat
  | .hash => 176
  | .digest => 192

def CallSite.target (image : Image) : CallSite → Int
  | .hash => image.linked.shaOffset
  | .digest => image.linked.digestOffset

def CallSite.instruction (image : Image) (site : CallSite) : Instr :=
  call site.offset (site.target image)

theorem call_site_exact (image : Image) (site : CallSite) :
    decodeAt image.linked site.offset = some (site.instruction image) := by
  cases image <;> cases site <;> decide +kernel

def called (image : Image) (base : BitVec 64) (site : CallSite) (s : State) : State :=
  (s.writeReg64 .lr (base + BitVec.ofNat 64 (site.offset + 4))).setPC
    (base + BitVec.ofInt 64 (site.target image))

theorem call_fetched (image : Image) (base : BitVec 64) (site : CallSite) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 site.offset)
    (loaded : (codeAt image.linked base).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedExecution (text image base) s [instructionObservation (site.instruction image) s]
      (called image base site s) := by
  have small : site.offset < 2 ^ 64 := by cases site <;> decide +kernel
  have declared : (text image base .wrapper).fetch s.pc = some (site.instruction image) := by
    change (((codeAt image.linked base).readWordOff (s.pc - base).toNat).bind Arm64.decode) = _
    rw [pc, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
    exact call_site_exact image site
  have jump : Crypto.ChaCha20.ARM64.execute (site.instruction image) s = called image base site s :=
    call_addresses site.offset (site.target image) s base pc
  exact jump ▸ LinkedExecution.step (imageAt := text image base) (routine := Routine.wrapper)
    (.call _) live declared (loaded_fetch_of_fetch loaded declared)
    (.nil _ ((congrArg State.status jump).trans live))

end Crypto.Kzg.Challenge.ARM64
