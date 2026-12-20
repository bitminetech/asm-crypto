import Proofs.KzgVerifyBlobKzgProofBatch.ARMPacketCopy
import Proofs.KzgVerifyImpl.ARMWordReplay
import Proofs.BlsFp12CyclotomicPow.ARMZeroTrace
import Proofs.AES128CTR.ARM64Registers

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketPad

open Arm64 (State Instr)
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (run_append addImm checkStraightLine)
open Crypto.AES128CTR.ARM64 (decoded_register_frame RegisterFrame)
open Crypto.BlsFp12CyclotomicPow.ARM64 (zeroPair zero_prefix)
open Crypto.BlsFp12Conjugate.ARM64 (pairTarget)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.Baseline (Address)

open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Dispatch (Placement)
def zeroStart : List Instr := [addImm .x12 .x28 824]
def padCode := zeroStart ++ List.replicate 3 zeroPair

def checked (p : Placement) := checkStraightLine (Calls.program p) 1392 padCode

theorem pad_checked {p : Placement} (placed : p ∈ arm64ShaCalls) :
    checked p = true := by
  have all : (arm64ShaCalls).all (checked) = true := by decide +kernel
  exact List.all_eq_true.mp all p placed

theorem zero_start (s : State) :
    runDecoded (zeroStart) s = (s.writeReg64 .x12 (s.readReg64 .x28 + 824#64)).advancePC := by
  simp (config := {decide := true}) [zeroStart, addImm, runDecoded,
    Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_add,
    Arm64.State.readReg, Arm64.State.writeReg]

def padKeep (r : Nat) := r != 12

theorem pad_effect (s : State)
    (write : ∀ i : Fin 6, s.mem.canWrite (s.readReg64 .x28 + 824#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    let out := runDecoded (padCode) s
    out.mem = writeWords s.mem (s.readReg64 .x28 + 824#64) (fun _ => 0#64) 6 ∧
    out.status = s.status ∧ out.pc = s.pc + 16#64 ∧ out.sp = s.sp ∧ RegisterFrame padKeep s out := by
  refine ⟨?_,?_,?_,?_,decoded_register_frame padKeep _ s (by decide +kernel)⟩
  all_goals
    rw [padCode, run_append, zero_start]
    have h := zero_prefix ((s.writeReg64 .x12 (s.readReg64 .x28 + 824#64)).advancePC) 3 write
  · exact h.memory
  · exact h.live
  · refine h.pc.trans ?_
    change s.pc + 4#64 + 12#64 = _
    rw [BitVec.add_assoc]; rfl
  · exact h.stack

#print axioms pad_checked
#print axioms zero_start
#print axioms pad_effect

end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketPad
