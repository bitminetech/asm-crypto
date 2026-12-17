import Proofs.KzgComputeBlobKzgProof.X86Dispatch
import Proofs.KzgComputeBlobKzgProof.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeBlobKzgProof.X86_64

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

theorem check_return (site : u.rip = base + 102#64)
    (live : u.ms = none) (target : canonical (base + 197#64) = true)
    (possible : u.regs.get .rax = 0 ∨ u.regs.get .rax = 10)
    : (checked u).rip = base + (if u.regs.get .rax = 0 then 106#64 else 197#64) ∧
      (checked u).mem = u.mem ∧ (checked u).regs = u.regs ∧ (checked u).ms = none := by
  have dest : canonical (u.rip + 95#64) = true := by rw [site,BitVec.add_assoc];exact target
  obtain ⟨eq,regs,mem,ok⟩ := status_effect u live dest possible
  refine ⟨?_,mem,regs,ok⟩
  rw [checked,eq,site,BitVec.add_assoc]
  split <;> rfl

theorem resume_parser {call : Crypto.Kzg.BlobToPoly.X86_64.Invocation (parseBase base)}
    (entry : call.cpu = u)
    (result : Crypto.Kzg.BlobToPoly.X86_64.Result call v)
    (stack : u.regs.get .rsp = localStack s)
    (link : u.mem.readSize .q (u.regs.get .rsp) = base + 102#64) :
    Resume s u v ∧ v.rip = base + 102#64 ∧
    (v.regs.get .rax = 0 ∨ v.regs.get .rax = 10) ∧
    v.regs.get .r14 = u.regs.get .r14 ∧
    v.regs.get .r13 = u.regs.get .r13 ∧
    v.regs.get .r12 = u.regs.get .r12 ∧
    v.regs.get .rbp = u.regs.get .rbp ∧
    v.regs.get .rbx = u.regs.get .rbx := by
  subst u
  have sp : v.regs.get .rsp = s.regs.get .rsp - 56#64 := by
    rw [result.stack,stack,localStack]
    bv_kernel
  refine ⟨⟨sp,result.live,(congrArg (fun p => (p.1,p.2.1,p.2.2.2.1,p.2.2.2.2.1,p.2.2.2.2.2)) result.platform)⟩,(result.returned).trans link,?_,
    result.saved 4,
    result.saved 3,
    result.saved 2,
    result.saved 1,
    result.saved 0⟩
  rw [result.status,BlobToPoly.status]
  split <;> simp


end Crypto.Kzg.ComputeBlobKzgProof.X86_64
