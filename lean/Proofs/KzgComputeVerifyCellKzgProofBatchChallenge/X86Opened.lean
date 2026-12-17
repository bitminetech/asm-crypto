import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86EntryData
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64)

open Crypto.Baseline (Region)
open Crypto.HMACSHA256.X86_64 (savedOffset)

structure BeforeWrite (s u : Cpu) : Prop where
  stack : u.regs.get .rsp = s.regs.get .rsp - 72#64
  spillKept : Same (byteView (saved s).mem) (byteView u.mem) (spill s)
  outside : ∀ r, (Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64.stack s).Disjoint r → Same (byteView s.mem) (byteView u.mem) r
  live : u.ms = none

variable {s u w : Cpu} {b : Buffers} {q : Request} {fixed : Region → Prop}

theorem BeforeWrite.move (h : BeforeWrite s u) (k : Unchanged u w) : BeforeWrite s w := by
  refine ⟨k.stack.trans h.stack,?_,?_,k.live⟩
  · rw [k.memory]
    exact h.spillKept
  · rw [k.memory]
    exact h.outside

theorem BeforeWrite.finish (h : BeforeWrite s u) (a : EntryData s b q fixed) :
    FinishReady s u :=
  restore_saved a.spill_valid h.spillKept h.live h.stack
    (a.regions.constantsValid _ a.link) (h.outside _ (a.stack_fixed a.link)) a.target

theorem BeforeWrite.result (h : BeforeWrite s u) (a : EntryData s b q fixed) :
    u.mem.readSize .q (u.regs.get .rsp + 80#64) = b.challenge := by
  rw [h.stack,show s.regs.get .rsp - 72#64 + 80#64 = s.regs.get .rsp + 8#64 by bv_omega,
    byteView_read64,← a.result,byteView_read64 s.mem]
  exact (h.outside _ (a.stack_fixed a.arg)).first (a.regions.constantsValid _ a.arg) (Nat.le_refl _)

theorem EntryData.opened (a : EntryData s b q fixed)
    (c : Captured (saved s) (execute capture (saved s)))
    (k : GuardKept (execute capture (saved s)) (afterGuard s)) :
    BeforeWrite s (afterGuard s) := by
  refine ⟨k.stack.trans (c.stack.trans (framed_stack s)),?_,?_,k.live⟩
  · rw [k.memory]
    exact keepBoth_away c a.local_frame.valid _ a.local_spill
  · intro r away
    rw [k.memory]
    exact (saved_away a.spill_valid (a.spill_apart away)).trans
      (keepBoth_away c a.local_frame.valid r (fun p hit => away p ⟨a.local_inside p hit.1,hit.2⟩))

#print axioms EntryData.opened
#print axioms BeforeWrite.finish
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
