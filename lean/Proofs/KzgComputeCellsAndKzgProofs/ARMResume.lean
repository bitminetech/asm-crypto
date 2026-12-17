import Proofs.KzgComputeCellsAndKzgProofs.ARMDispatch
import Proofs.KzgComputeCellsAndKzgProofs.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCellsAndKzgProofs.ARM64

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

theorem check_return (site : u.pc = base + 88#64)
    : (checked u).pc = base + (if u.readReg64 .x0 = 0 then 92#64 else 132#64) ∧
      (checked u).mem = u.mem ∧ (∀ r, (checked u).readReg64 r = u.readReg64 r) := by
  rw [checked,status_effect]
  simp only [Arm64.State.setPC,site,BitVec.add_assoc]
  split <;> exact ⟨rfl,trivial,fun _ => rfl⟩

theorem resume_parser {call : Crypto.Kzg.BlobToPoly.ARM64.Invocation (parseBase base)}
    (entry : call.cpu = u)
    (result : Crypto.Kzg.BlobToPoly.ARM64.Result call v)
    (stack : u.sp = localStack s)
    (link : u.readReg64 .lr = base + 88#64) :
    Resume s u v ∧ v.pc = base + 88#64 ∧
    (v.readReg64 .x0 = 0 ∨ v.readReg64 .x0 = 10) ∧
    v.readReg64 .x19 = u.readReg64 .x19 ∧
    v.readReg64 .x22 = u.readReg64 .x22 ∧
    v.readReg64 .x23 = u.readReg64 .x23 ∧
    v.readReg64 .x24 = u.readReg64 .x24 := by
  subst u
  refine ⟨⟨result.abi.stack.trans stack,result.live,result.abi.threadPointer,result.abi.vectors,
    result.abi.fpsr,congrFun result.abi.nonvolatile 0⟩,(result.returned).trans link,?_,
    congrFun result.abi.nonvolatile 1,
    congrFun result.abi.nonvolatile 4,
    congrFun result.abi.nonvolatile 5,
    congrFun result.abi.nonvolatile 6⟩
  rw [result.status,BlobToPoly.status]
  split <;> simp

theorem resume_coeff (result : Crypto.Kzg.EvalToCoeff.ARM64.Result (coeffBase base) u v)
    (stack : u.sp = localStack s)
    (link : u.readReg64 .lr = base + 104#64) :
    Resume s u v ∧ v.pc = base + 104#64 ∧
    v.readReg64 .x0 = 0 ∧
    v.readReg64 .x19 = u.readReg64 .x19 ∧
    v.readReg64 .x22 = u.readReg64 .x22 ∧
    v.readReg64 .x23 = u.readReg64 .x23 ∧
    v.readReg64 .x24 = u.readReg64 .x24 := by
  refine ⟨⟨result.abi.stack.trans stack,result.live,result.abi.threadPointer,result.abi.vectors,
    result.abi.fpsr,congrFun result.abi.nonvolatile 0⟩,(result.returns).trans link,result.status,
    congrFun result.abi.nonvolatile 1,
    congrFun result.abi.nonvolatile 4,
    congrFun result.abi.nonvolatile 5,
    congrFun result.abi.nonvolatile 6⟩


end Crypto.Kzg.ComputeCellsAndKzgProofs.ARM64
