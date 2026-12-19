import Proofs.KzgVerifyImpl.ARMWordReplay
import Proofs.BlsFp12CyclotomicPow.ARMZeroTrace
import Proofs.AES128CTR.ARM64Registers

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyImpl.ARM64

open Arm64 (State Instr)
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (run_append addImm checkStraightLine)
open Crypto.AES128CTR.ARM64 (decoded_register_frame RegisterFrame)
open Crypto.BlsFp12CyclotomicPow.ARM64 (zeroPair zero_prefix)
open Crypto.BlsFp12Conjugate.ARM64 (pairTarget)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.Baseline (Address)

def padOffset (second : Bool) : Address := if second then 824 else 392
def padPC (second : Bool) : Nat := if second then 616 else 340
def zeroStart (second : Bool) : List Instr := [addImm .x12 .x22 (if second then 824 else 392)]
def padCode (second : Bool) := zeroStart second ++ List.replicate 3 zeroPair

theorem pad_checked (second : Bool) :
    checkStraightLine program (padPC second) (padCode second) = true := by
  cases second <;> decide +kernel

theorem zero_start (second : Bool) (s : State) :
    runDecoded (zeroStart second) s = (s.writeReg64 .x12 (s.readReg64 .x22 + padOffset second)).advancePC := by
  cases second <;> simp (config := {decide := true}) [zeroStart, padOffset, addImm, runDecoded,
    Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_add,
    Arm64.State.readReg, Arm64.State.writeReg]

def padKeep (r : Nat) := r != 12

theorem pad_effect (second : Bool) (s : State)
    (write : ∀ i : Fin 6, s.mem.canWrite (s.readReg64 .x22 + padOffset second + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    let out := runDecoded (padCode second) s
    out.mem = writeWords s.mem (s.readReg64 .x22 + padOffset second) (fun _ => 0#64) 6 ∧
    out.status = s.status ∧ out.pc = s.pc + 16#64 ∧ out.sp = s.sp ∧ RegisterFrame padKeep s out := by
  refine ⟨?_,?_,?_,?_,decoded_register_frame padKeep _ s (by cases second <;> decide +kernel)⟩
  all_goals
    rw [padCode, run_append, zero_start]
    have h := zero_prefix ((s.writeReg64 .x12 (s.readReg64 .x22 + padOffset second)).advancePC) 3 write
  · exact h.memory
  · exact h.live
  · refine h.pc.trans ?_
    change s.pc + 4#64 + 12#64 = _
    rw [BitVec.add_assoc]; rfl
  · exact h.stack

#print axioms pad_checked
#print axioms zero_start
#print axioms pad_effect

end Crypto.Kzg.VerifyImpl.ARM64
