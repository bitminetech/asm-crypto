import Proofs.KzgComputeCells.X86Dispatch
import Proofs.KzgComputeCells.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCells.X86_64

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open X86
open Crypto.Kzg.FrPow.X86_64 (abiPlatform)

def checked (s : Cpu) := step statusBranch (step testStatus s)

structure Resume (s start u : Cpu) : Prop where
  stack : u.regs.get .rsp = s.regs.get .rsp - 56#64
  live : u.ms = none
  platform : abiPlatform u = abiPlatform start

variable {profile : Profile} {base : Val} {s u v : Cpu} {n : Nat}

theorem check_return (site : u.rip = base + 62#64)
    (live : u.ms = none) (target : canonical (base + 105#64) = true)
    (possible : u.regs.get .rax = 0 ∨ u.regs.get .rax = 10)
    : (checked u).rip = base + (if u.regs.get .rax = 0 then 66#64 else 105#64) ∧
      (checked u).mem = u.mem ∧ (checked u).regs = u.regs ∧ (checked u).ms = none := by
  have dest : canonical (u.rip + 43#64) = true := by rw [site,BitVec.add_assoc];exact target
  obtain ⟨eq,regs,mem,ok⟩ := status_effect u live dest possible
  refine ⟨?_,mem,regs,ok⟩
  rw [checked,eq,site,BitVec.add_assoc]
  split <;> rfl

theorem resume_parser {call : Crypto.Kzg.BlobToPoly.X86_64.Invocation (parseBase base)}
    (entry : call.cpu = u)
    (result : Crypto.Kzg.BlobToPoly.X86_64.Result call v)
    (stack : u.regs.get .rsp = localStack s)
    (link : u.mem.readSize .q (u.regs.get .rsp) = base + 62#64) :
    Resume s u v ∧ v.rip = base + 62#64 ∧
    (v.regs.get .rax = 0 ∨ v.regs.get .rax = 10) ∧
    v.regs.get .r12 = u.regs.get .r12 ∧
    v.regs.get .r13 = u.regs.get .r13 := by
  subst u
  have sp : v.regs.get .rsp = s.regs.get .rsp - 56#64 := by
    rw [result.stack,stack,localStack]
    bv_decide
  refine ⟨⟨sp,result.live,(congrArg (fun p => (p.1,p.2.1,p.2.2.2.1,p.2.2.2.2.1,p.2.2.2.2.2)) result.platform)⟩,(result.returned).trans link,?_,
    result.saved 2,
    result.saved 3⟩
  rw [result.status,BlobToPoly.status]
  split <;> simp

theorem resume_coeff (result : Crypto.Kzg.EvalToCoeff.X86_64.Result profile.coeff (coeffBase base) u v)
    (stack : u.regs.get .rsp = localStack s)
    (link : u.mem.readSize .q (u.regs.get .rsp) = base + 84#64) :
    Resume s u v ∧ v.rip = base + 84#64 ∧
    v.regs.get .rax = 0 ∧
    v.regs.get .r12 = u.regs.get .r12 ∧
    v.regs.get .r13 = u.regs.get .r13 ∧
    v.regs.get .r14 = u.regs.get .r14 := by
  have sp : v.regs.get .rsp = s.regs.get .rsp - 56#64 := by
    rw [result.stack,stack,localStack]
    bv_decide
  refine ⟨⟨sp,result.live,result.platform⟩,(result.link).trans link,result.status,
    result.saved 2,
    result.saved 3,
    result.saved 4⟩

theorem resume_extend (result : Crypto.Kzg.ExtendedCells.X86_64.Result profile.extend (extendBase base) u v)
    (stack : u.regs.get .rsp = localStack s)
    (link : u.mem.readSize .q (u.regs.get .rsp) = base + 105#64) :
    Resume s u v ∧ v.rip = base + 105#64 ∧
    v.regs.get .rax = 0 := by
  have sp : v.regs.get .rsp = s.regs.get .rsp - 56#64 := by
    rw [result.stack,stack,localStack]
    bv_decide
  refine ⟨⟨sp,result.live,result.platform⟩,(result.link).trans link,result.status⟩

end Crypto.Kzg.ComputeCells.X86_64
