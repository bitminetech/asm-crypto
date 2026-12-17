import Proofs.KzgComputeBlobKzgProof.X86ValidateStage

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeBlobKzgProof.X86_64

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {rom : Region → Prop}

variable {profile : Profile} {base : Val} {s t u v : Cpu} {size tick : Nat}

variable {c : Invocation rom profile base s size} {d : Invocation rom profile base t size}


open X86
open Crypto.Kzg.FrPow.X86_64 (abiPlatform)

def pointChecked (s : Cpu) := step invalidBranch (step testValidate s)

theorem check_point (site : u.rip = base + 75#64)
    (live : u.ms = none) (target : canonical (base + 232#64) = true)
    (possible : u.regs.get .rax = 0 ∨ u.regs.get .rax = 5)
    : (pointChecked u).rip = base + (if u.regs.get .rax = 0 then 84#64 else 232#64) ∧
      (pointChecked u).mem = u.mem ∧ (pointChecked u).regs = u.regs ∧ (pointChecked u).ms = none := by
  have dest : canonical (u.rip + 157#64) = true := by rw [site,BitVec.add_assoc];exact target
  obtain ⟨eq,regs,mem,ok⟩ := invalid_effect u live dest possible
  refine ⟨?_,mem,regs,ok⟩
  rw [pointChecked,eq,site,BitVec.add_assoc]
  split <;> rfl

theorem resume_validator {env : Environment c} {load : ValidationLoad c}
    {events : Trace}  (a : Validating c u)
    (run : ValidateRun load a.call a.args env tick events v) :
    v.regs.get .rax = Crypto.KzgValidateG1.status (commitmentBytes s) ∧
    Resume s s v ∧ v.rip = base + 75#64 ∧
    (v.regs.get .rax = 0 ∨ v.regs.get .rax = 5) ∧
    v.regs.get .rbp = u.regs.get .rbp ∧
    v.regs.get .r12 = u.regs.get .r12 ∧
    v.regs.get .r14 = u.regs.get .r14 ∧
    v.regs.get .r13 = u.regs.get .r13 ∧
    v.regs.get .rbx = u.regs.get .rbx := by
  have result := run.result
  have status := result.status.trans (congrArg Crypto.KzgValidateG1.status a.bytes)
  have sp : v.regs.get .rsp = s.regs.get .rsp - 56#64 := by
    rw [result.abi.stack]
    change u.regs.get .rsp + 8#64 = _
    rw [a.args.stack,localStack]
    bv_kernel
  refine ⟨status,a.anchor.after ⟨sp,result.abi.live,
    congrArg (fun p => (p.1,p.2.1,p.2.2.2.1,p.2.2.2.2.1,p.2.2.2.2.2)) result.platform⟩,
    result.abi.returnPC.trans a.link,?_,result.abi.saved 1,result.abi.saved 2,result.abi.saved 4,result.abi.saved 3,result.abi.saved 0⟩
  rw [status,Crypto.KzgValidateG1.status]
  split <;> simp

#print axioms resume_validator
end Crypto.Kzg.ComputeBlobKzgProof.X86_64
