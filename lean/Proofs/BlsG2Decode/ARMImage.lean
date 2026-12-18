import Proofs.BlsG2Decode.ARMCode
import Proofs.BlsG2Uncompress.ARMLinked
import Proofs.BlsG2InSubgroup.ARMLinked

set_option maxRecDepth 12500
set_option maxHeartbeats 3000000

namespace Crypto.BlsG2Decode.ARM64

open Arm64 (State Instr)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (addImm routineImage decodeAt checkStraightLine fragment_replay
  checkStraightLine_permitted callerEnter callerLeave)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.X25519.Mul.ARM64 (mov)
open Crypto.BlsG2Decode.Image
open Crypto.BlsFp2Sqrt.ARM64 (compare_branch_state compare_branch_pure)

inductive ImageKind where
  | wrapper
  | parser (part : BlsG2Uncompress.ARM64.Image)
  | subgroup (part : BlsG2InSubgroup.ARM64.Image)

def imageAt (base : Address) : ImageKind → Arm64.Program
  | .wrapper => wrapper base
  | .parser part => BlsG2Uncompress.ARM64.imageAt (parserBase base) part
  | .subgroup part => part.program (subgroupBase base)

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
    (run : LinkedExecution (BlsG2Uncompress.ARM64.imageAt (parserBase base)) s events t) :
    LinkedExecution (imageAt base) s events t :=
  embed .parser (fun _ => rfl) run

theorem embed_subgroup {base : Address} {s t : State} {events : List InstructionObservation}
    (run : LinkedExecution (fun i : BlsG2InSubgroup.ARM64.Image => i.program (subgroupBase base)) s events t) :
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

#print axioms embed_parser
#print axioms embed_subgroup
#print axioms segment
#print axioms branch

end Crypto.BlsG2Decode.ARM64
