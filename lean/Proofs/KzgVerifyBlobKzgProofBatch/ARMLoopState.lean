import Proofs.KzgVerifyBlobKzgProofBatch.ARMLoopPlaced
import Proofs.BlsPairingCheck.Write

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


variable {base : BitVec 64} {i n : Nat} {s : State}

theorem guard_state (l : Loop) (pc : s.pc = base + BitVec.ofNat 64 (armSite l).offset)
    (row : (s.readReg64 .x26).toNat = i) (count : (s.readReg64 .x25).toNat = n) :
    let t := runDecoded (test l) s
    t.pc = (if i < n then base + BitVec.ofNat 64 (armSite l).offset + 8#64
      else base + BitVec.ofNat 64 (armSite l).stop) ∧
    t.sp = s.sp ∧ t.mem = s.mem ∧ t.readReg64 .x25 = s.readReg64 .x25 ∧ t.readReg64 .x26 = s.readReg64 .x26 := by
  rw [branch l s,row,count,pc]
  refine ⟨?_,?_,?_,?_,?_⟩
  · split
    · rfl
    · rw [BitVec.add_assoc]
      cases l <;> rfl
  all_goals rfl

theorem back_state (l : Loop) (pc : s.pc = base + BitVec.ofNat 64 (armSite l).backOffset)
    (row : (s.readReg64 .x26).toNat = i)
    (count : (s.readReg64 .x25).toNat = n) (lt : i < n) :
    let t := runDecoded (back l) s
    t.pc = base + BitVec.ofNat 64 (armSite l).offset ∧ t.sp = s.sp ∧
    t.readReg64 .x25 = s.readReg64 .x25 ∧ (t.readReg64 .x26).toNat = i+1 := by
  have next := (increment (s.readReg64 .x26) (s.readReg64 .x25)
    (by rwa [row,count])).1
  rw [row] at next
  rw [advance l s,pc]
  refine ⟨?_,?_,?_,?_⟩
  · rw [BitVec.add_assoc]
    cases l <;> rfl
  · rfl
  · rfl
  · exact next

#print axioms guard_state
#print axioms back_state
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Loops
