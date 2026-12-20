import Proofs.BlsFastAggregateVerifyCached.RISCVPrefix

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.BlsFastAggregateVerifyCached.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : CPU}

attribute [local irreducible] start checked


variable {keys : KeyTable} {old : Cache}


theorem chosen_count (s : CPU) : count s = (memory (chosen s)).read64
    (s.reg 11#5+16#64) := rfl

theorem chosen_pc (s : CPU) :
    (chosen s).pc = s.pc + if count s = 0#64 then 384#64 else 30#64 := rfl

theorem chosen_stack (s : CPU) : (chosen s).reg 2#5 = s.reg 2#5 := by
  simp (config := {decide := true}) [chosen,CPU.reg,CPU.put]

theorem chosen_fixed (s : CPU) : BlsXmd.RISCV64.Plain s (chosen s) := by
  constructor <;> simp (config := {decide := true}) [chosen,CPU.reg,CPU.put]

variable (p : Entry l msg dst base a) (e : l.table.Encoding keys old (memory a))

include p e in
theorem Entry.count_eq : count (checked a) = BitVec.ofNat 64 l.table.indices.length := by
  rw [chosen_count,p.arg_indices]
  exact (p.choose_table e).length

include p e in
theorem Entry.choice_pc (fit : l.fits) :
    (chosen (checked a)).pc = if l.table.indices = [] then base + BitVec.ofNat 64 (reportOffset false)
      else base + 74#64 := by
  rw [chosen_pc,p.count_eq e,p.next_pc fit]
  by_cases h : l.table.indices = []
  · rw [if_pos (p.inputs.valid.table.zero_length.mpr h),if_pos h,BitVec.add_assoc]
    rfl
  · rw [if_neg (mt p.inputs.valid.table.zero_length.mp h),if_neg h,BitVec.add_assoc]
    rfl

include p e in
theorem Entry.empty_ready (fit : l.fits) (empty : l.table.indices = []) :
    Ready l base false a (chosen (checked a)) := by
  have pc := p.choice_pc e fit
  rw [if_pos empty] at pc
  refine ⟨pc,(chosen_stack _).trans p.checked_stack,p.choose_saved,
    p.choose_zero fit empty,?_⟩
  exact ⟨(chosen_fixed _).gp.trans p.fixed.gp,(chosen_fixed _).tp.trans p.fixed.tp⟩

#print axioms chosen_count
#print axioms chosen_pc
#print axioms chosen_stack
#print axioms chosen_fixed
#print axioms Entry.count_eq
#print axioms Entry.choice_pc
#print axioms Entry.empty_ready

end Crypto.BlsFastAggregateVerifyCached.RISCV64.Stages
