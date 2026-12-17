import Proofs.KzgComputeBlobKzgProof.ARMValidateStage

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeBlobKzgProof.ARM64

open Arm64 (State)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {rom : Region → Prop}

variable {base : Word} {s t u v : State} {size tick : Nat}

variable {c : Invocation rom base s size} {d : Invocation rom base t size}


open Crypto.ChaCha20.ARM64 (execute)
open Crypto.ARM64.Imported (ModeledCPUABI)

def pointChecked (s : State) := execute invalidBranch s

theorem check_point (site : u.pc = base + 84#64)
    : (pointChecked u).pc = base + (if u.readReg64 .x0 = 0 then 88#64 else 244#64) ∧
      (pointChecked u).mem = u.mem ∧ (∀ r, (pointChecked u).readReg64 r = u.readReg64 r) := by
  rw [pointChecked,invalid_effect]
  simp only [Arm64.State.setPC,site,BitVec.add_assoc]
  split <;> exact ⟨rfl,trivial,fun _ => rfl⟩

theorem resume_validator {env : Environment rom base s size} {load : ValidationLoad c}
    {events : Trace}  (a : Validating c u)
    (run : ValidateRun load a.call a.args env tick events v) :
    v.readReg64 .x0 = Crypto.KzgValidateG1.status (commitmentBytes s) ∧
    Resume s s v ∧ v.pc = base + 84#64 ∧
    (v.readReg64 .x0 = 0 ∨ v.readReg64 .x0 = 5) ∧
    v.readReg64 .x20 = u.readReg64 .x20 ∧
    v.readReg64 .x21 = u.readReg64 .x21 ∧
    v.readReg64 .x23 = u.readReg64 .x23 ∧
    v.readReg64 .x25 = u.readReg64 .x25 ∧
    v.readReg64 .x24 = u.readReg64 .x24 ∧
    v.readReg64 .x19 = u.readReg64 .x19 := by
  have result := run.result
  have status := result.status.trans (congrArg Crypto.KzgValidateG1.status a.bytes)
  refine ⟨status,a.anchor.after ⟨result.stack.trans a.args.stack,result.live,result.platform.2.2.2,
    result.platform.2.1,result.platform.2.2.1,result.platform.1⟩,result.pc.trans a.link,?_,
    result.saved 3,result.saved 4,result.saved 6,result.saved 8,result.saved 7,result.saved 2⟩
  rw [status,Crypto.KzgValidateG1.status]
  split <;> simp

#print axioms resume_validator
end Crypto.Kzg.ComputeBlobKzgProof.ARM64
