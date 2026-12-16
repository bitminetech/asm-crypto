import Proofs.KzgEvaluate.X86Seed

set_option autoImplicit false
namespace Crypto.Kzg.Evaluate.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 2600000



open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace callAt)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.X86_64 (DataByte)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open Crypto.Keccak256 (byteLength)


open Crypto.Kzg.Evaluate.Image
open Crypto.Kzg.BatchInverse (Outside)
open Crypto.BlsG1Mul.Standard.X86_64 (called)

variable {c d : Context} {s t u v : Cpu}

theorem Public.domain_eq (same : Public c d) : c.domain = d.domain := by
  rw [Context.domain,Context.domain,same.base,same.adx]

theorem Public.resume_eq (same : Public c d) : c.resumePC = d.resumePC := by
  rw [Context.resumePC,Context.resumePC,same.base]

theorem jump_public (same : Public c d) (a : Initialized c.entry s) (b : Initialized d.entry t) :
    jumpEvents c s = jumpEvents d t := by
  have pc : s.rip = t.rip := by
    have eq : c.entry.rip = d.entry.rip := same.base
    rw [a.pc,b.pc,eq]

  have sp : s.regs.get .rsp = t.regs.get .rsp := a.registers.stack.trans ((congrArg Stack.low same.stack).trans b.registers.stack.symm)
  rw [jumpEvents,jumpEvents,same.adx,pc,sp]

theorem prelude_public (same : Public c d) (h : Ready c c.entry) (g : Ready d d.entry)
    (ls : Live c.entry) (lt : Live d.entry) :
    preludeTrace c = preludeTrace d ∧ (preludeTrace c).length ≤ 25 := by
  obtain ⟨eq,count⟩ := entry_public same h g ls lt
  unfold preludeTrace
  refine ⟨by rw [eq,jump_public same (h.reserve ls).2.1 (g.reserve lt).2.1],?_⟩
  rw [List.length_append]
  exact Nat.add_le_add count (show (jumpEvents c (reserved c.entry)).length ≤ 1 from Nat.le_refl _)

theorem seed_public (same : Public c d) (a : ReturnedDomain c s) (b : ReturnedDomain d t) :
    seedEvents s = seedEvents t ∧ (seedEvents s).length = 2 := by
  have pc : s.rip = t.rip := a.pc.trans (same.resume_eq.trans b.pc.symm)

  have sp : s.regs.get .rsp = t.regs.get .rsp := a.regs.stack.trans ((congrArg Stack.low same.stack).trans b.regs.stack.symm)
  unfold seedEvents
  have code : start = [BatchInverse.X86_64.zeroStatus,Crypto.Poly1305.X86_64.saveWord .rsp 32 .rax 5] := by decide +kernel
  rw [code]
  refine ⟨?_,rfl⟩


  simp only [parentTrace]
  rw [BatchInverse.X86_64.zero_status_step _ a.live,BatchInverse.X86_64.zero_status_step _ b.live]
  simp (config := {decide := true}) [BatchInverse.X86_64.zeroStatus,Crypto.Poly1305.X86_64.saveWord,Regs.get_set_ne,Crypto.P256.PointMul.X86_64.observes,
    Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,Crypto.ChaCha20.X86_64.fromReg,
    Ea.addr,Ea.offset,Size.bytes,pc,sp]

end Crypto.Kzg.Evaluate.X86_64
