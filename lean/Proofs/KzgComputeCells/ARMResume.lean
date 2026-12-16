import Proofs.KzgComputeCells.ARMDispatch
import Proofs.KzgComputeCells.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCells.ARM64

open Arm64 (State)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Crypto.ChaCha20.ARM64 (execute)
open Crypto.ARM64.Imported (ModeledCPUABI)

def checked (s : State) := execute statusBranch s

structure Resume (s start u : State) : Prop where
  stack : u.sp = localStack s
  live : u.status = .Running
  thread : u.tpidrEl0 = start.tpidrEl0
  vectors : u.vregs = start.vregs
  fpsr : u.fpsr = start.fpsr
  x18 : u.readReg64 .x18 = start.readReg64 .x18

variable {base : Word} {s u v : State} {n : Nat}

theorem check_return (site : u.pc = base + 80#64)
    : (checked u).pc = base + (if u.readReg64 .x0 = 0 then 84#64 else 124#64) ∧
      (checked u).mem = u.mem ∧ (∀ r, (checked u).readReg64 r = u.readReg64 r) := by
  rw [checked,status_effect]
  simp only [Arm64.State.setPC,site,BitVec.add_assoc]
  split <;> exact ⟨rfl,trivial,fun _ => rfl⟩

theorem resume_parser {call : Crypto.Kzg.BlobToPoly.ARM64.Invocation (parseBase base)}
    (entry : call.cpu = u)
    (result : Crypto.Kzg.BlobToPoly.ARM64.Result call v)
    (stack : u.sp = localStack s)
    (link : u.readReg64 .lr = base + 80#64) :
    Resume s u v ∧ v.pc = base + 80#64 ∧
    (v.readReg64 .x0 = 0 ∨ v.readReg64 .x0 = 10) ∧
    v.readReg64 .x21 = u.readReg64 .x21 ∧
    v.readReg64 .x22 = u.readReg64 .x22 := by
  subst u
  refine ⟨⟨result.abi.stack.trans stack,result.live,result.abi.threadPointer,result.abi.vectors,
    result.abi.fpsr,congrFun result.abi.nonvolatile 0⟩,(result.returned).trans link,?_,
    congrFun result.abi.nonvolatile 3,
    congrFun result.abi.nonvolatile 4⟩
  rw [result.status,BlobToPoly.status]
  split <;> simp

theorem resume_coeff (result : Crypto.Kzg.EvalToCoeff.ARM64.Result (coeffBase base) u v)
    (stack : u.sp = localStack s)
    (link : u.readReg64 .lr = base + 100#64) :
    Resume s u v ∧ v.pc = base + 100#64 ∧
    v.readReg64 .x0 = 0 ∧
    v.readReg64 .x21 = u.readReg64 .x21 ∧
    v.readReg64 .x22 = u.readReg64 .x22 ∧
    v.readReg64 .x23 = u.readReg64 .x23 := by
  refine ⟨⟨result.abi.stack.trans stack,result.live,result.abi.threadPointer,result.abi.vectors,
    result.abi.fpsr,congrFun result.abi.nonvolatile 0⟩,(result.returns).trans link,result.status,
    congrFun result.abi.nonvolatile 3,
    congrFun result.abi.nonvolatile 4,
    congrFun result.abi.nonvolatile 5⟩

theorem resume_extend (result : Crypto.Kzg.ExtendedCells.ARM64.Result (extendBase base) u v)
    (stack : u.sp = localStack s)
    (link : u.readReg64 .lr = base + 120#64) :
    Resume s u v ∧ v.pc = base + 120#64 ∧
    v.readReg64 .x0 = 0 := by
  refine ⟨⟨result.abi.stack.trans stack,result.live,result.abi.threadPointer,result.abi.vectors,
    result.abi.fpsr,congrFun result.abi.nonvolatile 0⟩,(result.returns).trans link,result.status⟩

end Crypto.Kzg.ComputeCells.ARM64
