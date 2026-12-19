import Proofs.KzgTrustedSetupOfBytes.RISCVReport
import Proofs.KzgTrustedSetupOfBytes.Answer
import Proofs.KzgTrustedSetupOfBytes.RISCVScreen

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.TrustedSetupOfBytes.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {v : Input} {l : Layout v} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.KzgTrustedSetupOfBytes.Image

variable {b : CPU}

attribute [local irreducible] start prepared

structure Ready {v : Input} (l : Layout v) (base : Address) (short : Route) (a s : CPU) : Prop where
  pc : s.pc = base + BitVec.ofNat 64 (reportOffset short)
  sp : s.reg 2#5 = (stack a).body
  saved : Unchanged (memory (start a)) (memory s) (stack a).localFrame
  answer : Answer l (stack a) (memory a) (memory s) (BitVec.ofNat 64 short.toNat)
  fixed : BlsXmd.RISCV64.Plain a s

theorem Entry.reject (p : Entry l base a) (bad : ¬Sized v) :
    Ready l base .invalid a (screen v a) := by
  have z := fixed v a
  have mem : (screen v a).mem = (start a).mem := by
    rw [z.mem]
    unfold prepared
    rfl
  have stk : (screen v a).reg 2#5 = (stack a).body := by
    rw [z.stack]
    unfold prepared
    simpa (config := {decide := true}) [Wrapper.moved,CPU.reg,CPU.put,stack,Stack.body] using p.capture.stack
  refine ⟨?_,stk,?_,Answer.short (p.screen_frame.effect _) bad,?_⟩
  · rw [p.screen_pc,if_neg bad]; rfl
  · unfold memory
    rw [mem]
    exact fun _ _ => rfl
  · constructor
    · refine z.gp.trans ?_; unfold prepared
      simpa (config := {decide := true}) [Wrapper.moved,CPU.reg,CPU.put] using p.capture.gp
    · refine z.tp.trans ?_; unfold prepared
      simpa (config := {decide := true}) [Wrapper.moved,CPU.reg,CPU.put] using p.capture.tp

variable {short : Route}

theorem Ready.exit (p : Entry l base a) (h : Ready l base short a s) :
    Exit a (report short s) := by

  refine ⟨spill_valid p.inputs.room,?_,spill_kept p.inputs.room p.capture h.saved,?_,?_⟩
  · simpa (config := {decide := true}) [report,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_advance] using h.sp
  · simpa (config := {decide := true}) [report,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_advance] using h.fixed.gp
  · simpa (config := {decide := true}) [report,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_advance] using h.fixed.tp

#print axioms Entry.reject
#print axioms Ready.exit

end Crypto.Kzg.TrustedSetupOfBytes.RISCV64.Stages
