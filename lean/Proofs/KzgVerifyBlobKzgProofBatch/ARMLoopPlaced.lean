import Proofs.KzgVerifyBlobKzgProofBatch.ARMReplay
import Proofs.KzgVerifyBlobKzgProofBatch.ARMPointCall

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 130000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Loops
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents savedRegister)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine run_append)


open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.ARM64.Linked (LinkedExecution)

theorem placed (l : Loop) {p : Placement} (profile : p ∈ arm64ShaCalls) :
    checkStraightLine (Calls.program p) (armSite l).offset (test l) = true ∧
    checkStraightLine (Calls.program p) (armSite l).backOffset (back l) = true := by
  have all : (arm64ShaCalls).all (fun q =>
      checkStraightLine (Calls.program q) (armSite l).offset (test l) &&
      checkStraightLine (Calls.program q) (armSite l).backOffset (back l)) = true := by
    cases l <;> decide +kernel
  exact Bool.and_eq_true_iff.mp (List.all_eq_true.mp all _ profile)

#print axioms placed

theorem placed_test (l : Loop) (base : BitVec 64) (s : State) {p : Placement} (profile : p ∈ arm64ShaCalls)
    (pc : s.pc = base + BitVec.ofNat 64 (armSite l).offset)
    (code : (Calls.program p base).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedExecution (fun _ : Unit => Calls.program p base) s (decodedEvents (test l) s) (runDecoded (test l) s) :=
  PointArgs.sequence (placed l profile).1 pc code (by rw [branch];exact live)

#print axioms placed_test

theorem placed_back (l : Loop) (base : BitVec 64) (s : State) {p : Placement} (profile : p ∈ arm64ShaCalls)
    (pc : s.pc = base + BitVec.ofNat 64 (armSite l).backOffset)
    (code : (Calls.program p base).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedExecution (fun _ : Unit => Calls.program p base) s (decodedEvents (back l) s) (runDecoded (back l) s) :=
  PointArgs.sequence (placed l profile).2 pc code (by rw [advance];exact live)

#print axioms placed_back

end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Loops
