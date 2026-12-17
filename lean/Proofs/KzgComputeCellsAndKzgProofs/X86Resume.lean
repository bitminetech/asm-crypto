import Proofs.KzgComputeCellsAndKzgProofs.X86Dispatch
import Proofs.KzgComputeCellsAndKzgProofs.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCellsAndKzgProofs.X86_64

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

theorem check_return (site : u.rip = base + 75#64)
    (live : u.ms = none) (target : canonical (base + 123#64) = true)
    (possible : u.regs.get .rax = 0 ∨ u.regs.get .rax = 10)
    : (checked u).rip = base + (if u.regs.get .rax = 0 then 79#64 else 123#64) ∧
      (checked u).mem = u.mem ∧ (checked u).regs = u.regs ∧ (checked u).ms = none := by
  have dest : canonical (u.rip + 48#64) = true := by rw [site,BitVec.add_assoc];exact target
  obtain ⟨eq,regs,mem,ok⟩ := status_effect u live dest possible
  refine ⟨?_,mem,regs,ok⟩
  rw [checked,eq,site,BitVec.add_assoc]
  split <;> rfl

theorem resume_parser {call : Crypto.Kzg.BlobToPoly.X86_64.Invocation (parseBase base)}
    (entry : call.cpu = u)
    (result : Crypto.Kzg.BlobToPoly.X86_64.Result call v)
    (stack : u.regs.get .rsp = localStack s)
    (link : u.mem.readSize .q (u.regs.get .rsp) = base + 75#64) :
    Resume s u v ∧ v.rip = base + 75#64 ∧
    (v.regs.get .rax = 0 ∨ v.regs.get .rax = 10) ∧
    v.regs.get .rbx = u.regs.get .rbx ∧
    v.regs.get .r13 = u.regs.get .r13 ∧
    v.regs.get .r14 = u.regs.get .r14 ∧
    v.regs.get .r15 = u.regs.get .r15 := by
  subst u
  have sp : v.regs.get .rsp = s.regs.get .rsp - 56#64 := by
    rw [result.stack,stack,localStack]
    rw [BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  refine ⟨⟨sp,result.live,(congrArg (fun p => (p.1,p.2.1,p.2.2.2.1,p.2.2.2.2.1,p.2.2.2.2.2)) result.platform)⟩,(result.returned).trans link,?_,
    result.saved 0,
    result.saved 3,
    result.saved 4,
    result.saved 5⟩
  rw [result.status,BlobToPoly.status]
  split <;> simp

theorem resume_coeff (result : Crypto.Kzg.EvalToCoeff.X86_64.Result profile.coeff (coeffBase base) u v)
    (stack : u.regs.get .rsp = localStack s)
    (link : u.mem.readSize .q (u.regs.get .rsp) = base + 94#64) :
    Resume s u v ∧ v.rip = base + 94#64 ∧
    v.regs.get .rax = 0 ∧
    v.regs.get .rbx = u.regs.get .rbx ∧
    v.regs.get .r13 = u.regs.get .r13 ∧
    v.regs.get .r14 = u.regs.get .r14 ∧
    v.regs.get .r15 = u.regs.get .r15 := by
  have sp : v.regs.get .rsp = s.regs.get .rsp - 56#64 := by
    rw [result.stack,stack,localStack]
    rw [BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  refine ⟨⟨sp,result.live,result.platform⟩,(result.link).trans link,result.status,
    result.saved 0,
    result.saved 3,
    result.saved 4,
    result.saved 5⟩


end Crypto.Kzg.ComputeCellsAndKzgProofs.X86_64
