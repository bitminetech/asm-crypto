import Proofs.BlsG1Neg.X86Scope
import Proofs.BlsG1Neg.X86Prefix

namespace Crypto.BlsG1Neg.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)
open Crypto.BlsFpNeg (Words negateWords modulus modulusWords)
open Crypto.BlsFpNeg.X86_64 (body body_context body_serial memoryWords program_end clobbers
  keeps_unclobbered writeWords)
open Crypto.X86_64 (byteView byteView_read64 read64_write64)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_outside)
open Crypto.ChaCha20.X86_64 (execute return_effect)

def called (s : Cpu) : Cpu := step call (prepared s)
def afterFp (s : Cpu) : Cpu := execute Crypto.BlsFpNeg.X86_64.program (called s)

private theorem program_keeps (ops : List Instr) (s : Cpu) (live : s.ms = none)
    (within : ∀ i ∈ ops, i ∈ body) (r : GPR) (keep : r ∉ clobbers) :
    (execute ops s).regs.get r = s.regs.get r := by
  induction ops generalizing s with
  | nil => rfl
  | cons i tail ih =>
    have member := within i List.mem_cons_self
    obtain ⟨after, unchanged⟩ := body_context i member s live
    exact (ih _ after (fun j hj => within j (List.mem_cons_of_mem _ hj))).trans
      (unchanged r (keeps_unclobbered i member r keep))

structure CalleeResult (s out : Cpu) : Prop where
  bytes : byteView out.mem = writeWords (byteView s.mem) (s.regs.get .rdi)
    (negateWords (memoryWords s (s.regs.get .rsi)))
  reference : Crypto.BlsFpNeg.Result (memoryWords s (s.regs.get .rsi)).bytes
    (negateWords (memoryWords s (s.regs.get .rsi))).bytes
  returns : out.rip = s.mem.readSize .q (s.regs.get .rsp)
  stack : out.regs.get .rsp = s.regs.get .rsp + 8#64
  live : out.ms = none

set_option maxRecDepth 8192 in
theorem callee_serial (s : Cpu) (live : s.ms = none)
    (const : memoryWords s (s.rip + BitVec.ofNat 64 Crypto.BlsFpNeg.x86ModulusOffset) = modulusWords)
    (canonicalInput : (memoryWords s (s.regs.get .rsi)).value < modulus)
    (canonicalResume : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (outputExtent : (⟨s.regs.get .rdi, 48⟩ : Region).Valid)
    (linkExtent : (⟨s.regs.get .rsp, 8⟩ : Region).Valid)
    (separate : (⟨s.regs.get .rdi, 48⟩ : Region).Disjoint ⟨s.regs.get .rsp, 8⟩) :
    CalleeResult s (execute Crypto.BlsFpNeg.X86_64.program s) := by
  let before := execute body s
  obtain ⟨bytes, running, value⟩ := body_serial s live const canonicalInput
  have stack : before.regs.get .rsp = s.regs.get .rsp := program_keeps body s live (fun _ h => h) _ (by decide)
  have link : before.mem.readSize .q (before.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
    rw [stack, byteView_read64, byteView_read64, show byteView before.mem = _ from bytes, writeWords]
    apply read64_eq_of_cells
    intro j
    apply writeWords_outside
    let p := s.regs.get .rsp + BitVec.ofNat 64 j.val
    have inLink : (⟨s.regs.get .rsp, 8⟩ : Region).Contains p :=
      caller_region_contains_offset _ linkExtent _ j.isLt
    exact caller_outside_delta _ outputExtent p (fun h => separate p ⟨h, inLink⟩)
  have after : before.stopped = false := by simp [Cpu.stopped, show before.ms = none from running]
  rw [program_end, return_effect before after (link.symm ▸ canonicalResume)]
  exact ⟨bytes, value, link, (Regs.get_set_same before.regs .rsp _).trans (congrArg (· + 8#64) stack), running⟩

end Crypto.BlsG1Neg.X86_64
