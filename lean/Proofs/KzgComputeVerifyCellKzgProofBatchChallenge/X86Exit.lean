import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86Fragments
import Proofs.KzgComputeChallenge.X86Finish

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 26000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (savedReg)
open Crypto.HMACSHA256.X86_64 (returnCode return_run restored_status savedOffset)
open Crypto.Kzg.FrInverse.X86_64 (execute_return)

theorem finish_code : finish = returnCode 24#64 4 := by
  rw [finish_bytes]
  rfl

structure FinishReady (s u : Cpu) : Prop where
  live : u.ms = none
  stack : u.regs.get .rsp = s.regs.get .rsp - 72#64
  link : u.mem.readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp)
  target : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  saved : ∀ i : Fin 6, u.mem.readSize .q (s.regs.get .rsp - 48#64 + BitVec.ofNat 64 (savedOffset i)) =
    s.regs.get (savedReg i)

theorem finish_effect {s u : Cpu} (h : FinishReady s u) :
    let v := execute finish u
    v.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
    v.regs.get .rsp = s.regs.get .rsp + 8#64 ∧ v.mem = u.mem ∧ v.ms = none ∧
    v.regs.get .rax = u.regs.get .rax ∧
    ∀ i : Fin 6, v.regs.get (savedReg i) = s.regs.get (savedReg i) := by
  have off : u.regs.get .rsp + 24#64 = s.regs.get .rsp - 48#64 := by rw [h.stack];bv_omega
  have link : u.regs.get .rsp + 24#64 + 48#64 = s.regs.get .rsp := by
    rw [off,BitVec.sub_add_cancel]
  have target : canonical (u.mem.readSize .q (u.regs.get .rsp + 24#64 + 48#64)) = true := by
    rw [link,h.link,h.target]
  have facts := execute_return u 24#64 h.live target
  rw [finish_code]
  refine ⟨facts.2.1.trans ?_,facts.1.trans ?_,facts.2.2.1,facts.2.2.2.1,?_,?_⟩
  · rw [link,h.link]
  · rw [off];bv_omega
  · change (X86.run (returnCode 24#64 4) u).regs.get .rax = _
    rw [return_run _ _ _ h.live target,restored_status]
  · intro i
    refine (facts.2.2.2.2 i).trans ?_
    rw [off]
    exact h.saved i

#print axioms finish_effect
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
