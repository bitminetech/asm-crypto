import Proofs.BlsG1InSubgroup.ARMFieldInvocation
import Proofs.BlsG1InSubgroup.ARMFieldPublic
import Proofs.BlsG1InSubgroup.ARMFieldResult

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace Crypto.BlsG1InSubgroup.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (ModeledCPUABI runDecoded)
open Crypto.BlsFp2Mul (fieldRegion fieldValue)
open Crypto.BlsFp6Mul (fromFp toFp)
open EthLib.Cryptography.Bls (Fp)
open scoped EthLib.Cryptography.Bls.Fp

def FieldStep.field (step : FieldStep) (a b : Fp) : Fp :=
  if step.add then a + b else a * b

def fieldScratch (s : State) : Crypto.Baseline.Region := ⟨s.sp - 32#64, 32⟩

structure FieldStageResult (step : FieldStep) (site : Nat) (base : Word) (s t : State) : Prop where
  pc : t.pc = base + BitVec.ofNat 64 (site + 4)
  sp : t.sp = s.sp
  status : t.status = .Running
  zero : t.readReg64 .x0 = 0
  input : t.readReg64 .x19 = s.readReg64 .x19
  output : t.readReg64 .x20 = s.readReg64 .x20
  infinity : t.readReg64 .x21 = s.readReg64 .x21
  guard : t.readReg64 .x22 = s.readReg64 .x22
  value : fieldValue t.mem (s.sp + step.result.zeroExtend 64) =
    fromFp (step.field (toFp (fieldValue s.mem (step.left.location base s)))
      (toFp (fieldValue s.mem (step.right.location base s))))
  frame : ∀ p, ¬ (fieldRegion (s.sp + step.result.zeroExtend 64)).Contains p →
    ¬ (fieldScratch s).Contains p → t.mem.cells p = s.mem.cells p

private theorem stage_result {step : FieldStep} {site : Nat} {base : Word} {s entry t : State}
    (entered : FieldEntered step site base s entry)
    (abi : ModeledCPUABI entry t) (ret : t.pc = entry.readReg64 .lr)
    (live : t.status = .Running) (zero : t.readReg64 .x0 = 0)
    (value : fieldValue t.mem (entry.readReg64 .x2) =
      fromFp (step.field (toFp (fieldValue entry.mem (entry.readReg64 .x0)))
        (toFp (fieldValue entry.mem (entry.readReg64 .x1)))))
    (frame : ∀ p, ¬ (fieldRegion (entry.readReg64 .x2)).Contains p →
      ¬ (fieldScratch entry).Contains p → t.mem.cells p = entry.mem.cells p) :
    FieldStageResult step site base s t := by
  refine ⟨ret.trans entered.lr, abi.stack.trans entered.sp, live, zero,
    (abi.x18_to_x30 19 (by decide)).trans entered.input,
    (abi.x18_to_x30 20 (by decide)).trans entered.output,
    (abi.x18_to_x30 21 (by decide)).trans entered.infinity,
    (abi.x18_to_x30 22 (by decide)).trans entered.guard, ?_, ?_⟩
  · rwa [entered.dst, entered.left, entered.right, entered.mem] at value
  · rwa [entered.dst, fieldScratch, entered.sp, entered.mem] at frame

namespace FieldMul

open Crypto.BlsFpMul.ARM64.StandardCall

theorem stage_facts {step : FieldStep} {site : Nat} {base : Word} {s entered : State}
    (entry : FieldEntered step site base s entered) (mul : step.add = false)
    (call : Call (productBase base)) (cpu : call.cpu = entered)
    (result : CallResult call (run call.cpu)) :
    FieldStageResult step site base s (run call.cpu) := by
  have value := ethlib_residue call result
  have outMem := serial_frame call
  apply stage_result entry
  · exact cpu ▸ result.abi
  · exact cpu ▸ result.returns
  · exact result.live
  · exact result.resultStatus
  · simpa only [FieldStep.field, mul, Bool.false_eq_true, ↓reduceIte, resultAddr, leftAddr, rightAddr, cpu] using value
  · simpa only [cpu, stackRegion, BlsFpMul.ARM64.frameAddress, fieldScratch, resultAddr] using outMem

end FieldMul

namespace FieldAdd

open Crypto.BlsFpAdd.ARM64.Standard

theorem stage_facts {step : FieldStep} {site : Nat} {base : Word} {s entered : State}
    (entry : FieldEntered step site base s entered) (add : step.add = true)
    (call : Call (sumBase base)) (cpu : call.cpu = entered)
    (facts : SerialResult call (runDecoded fullCode call.cpu)) :
    FieldStageResult step site base s (runDecoded fullCode call.cpu) := by
  have result := transport_result call facts rfl (fun _ _ => rfl)
  have value := ethlib_residue call
  have outMem := serial_frame call
  apply stage_result entry
  · exact cpu ▸ result.abi
  · exact cpu ▸ result.returns
  · exact result.live
  · exact result.status
  · simpa only [FieldStep.field, add, ↓reduceIte, resultAddr, leftAddr, rightAddr, cpu] using value
  · intro p away _
    exact (outMem p (by simpa only [resultAddr, cpu] using away)).trans
      (congrArg (fun state : State => state.mem.cells p) cpu)

end FieldAdd

end Crypto.BlsG1InSubgroup.ARM64
