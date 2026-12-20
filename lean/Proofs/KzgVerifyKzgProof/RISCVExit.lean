import Proofs.KzgVerifyKzgProof.RISCVReport
import Proofs.KzgVerifyKzgProof.Answer
import Proofs.KzgVerifyKzgProof.RISCVInspect

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyKzgProof.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {v : Input} {l : Layout} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.KzgVerifyKzgProof.Image

variable {b : CPU}

attribute [local irreducible] start

structure Closing (l : Layout) (v : Input) (base : Address) (short : Route) (a s : CPU) : Prop where
  pc : s.pc = base + BitVec.ofNat 64 (reportOffset short)
  sp : s.reg 2#5 = (stack a).body
  saved : Unchanged (memory (start a)) (memory s) (stack a).localFrame
  answer : Answer l v (stack a) (memory a) (memory s) (BitVec.ofNat 64 short.toNat)
  fixed : BlsXmd.RISCV64.Plain a s

theorem Entry.reject (p : Entry l v base a) (bad : v.capacity < required) :
    Closing l v base .tooSmall a (testedA a) := by

  have pc := p.first_pc
  rw [if_neg (Nat.not_le.mpr bad)] at pc

  refine ⟨pc,?_,fun _ _ => rfl,p.effect.short bad,⟨?_,?_⟩⟩
  · simpa (config := {decide := true}) [testedA,firstTest,prepared,Wrapper.moved,CPU.reg,CPU.put,stack,Stack.body] using p.capture.stack
  · simpa (config := {decide := true}) [testedA,firstTest,prepared,Wrapper.moved,CPU.reg,CPU.put] using p.capture.gp
  · simpa (config := {decide := true}) [testedA,firstTest,prepared,Wrapper.moved,CPU.reg,CPU.put] using p.capture.tp

variable {short : Route}

theorem Closing.exit (p : Entry l v base a) (h : Closing l v base short a s) :
    Exit a (report short s) := by

  refine ⟨spill_valid p.inputs.room,?_,spill_kept p.inputs.room p.capture h.saved,?_,?_⟩
  · simpa (config := {decide := true}) [report,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_advance] using h.sp
  · simpa (config := {decide := true}) [report,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_advance] using h.fixed.gp
  · simpa (config := {decide := true}) [report,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_advance] using h.fixed.tp

#print axioms Entry.reject
#print axioms Closing.exit

end Crypto.Kzg.VerifyKzgProof.RISCV64.Stages
