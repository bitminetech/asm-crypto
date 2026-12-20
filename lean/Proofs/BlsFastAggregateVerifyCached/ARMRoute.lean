import Proofs.BlsFastAggregateVerifyCached.ARMPrefix

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.BlsFastAggregateVerifyCached.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : State}

attribute [local irreducible] start checked


variable {keys : KeyTable} {old : Cache}
variable {fast : Bool}

theorem chosen_count (s : State) : count s = (memory (chosen s)).read64
    (s.readReg64 .x1+16#64) := rfl

theorem chosen_pc (s : State) :
    (chosen s).pc = s.pc + if count s = 0#64 then 608#64 else 36#64 := rfl

theorem chosen_stack (s : State) : (chosen s).sp = s.sp := rfl

theorem chosen_fixed (s : State) : BlsCoreVerify.ARM64.Stages.Fixed fast s (chosen s) :=
  ⟨rfl,BlsXmd.ARM64.vector_registers rfl,fun _ => rfl,rfl,rfl⟩

theorem chosen_live (s : State) : (chosen s).status = s.status := rfl

variable (p : Entry l msg dst base a) (e : l.table.Encoding keys old (memory a))

include p e in
theorem Entry.count_eq : count (checked a) = BitVec.ofNat 64 l.table.indices.length := by
  rw [chosen_count,p.arg_indices]
  exact (p.choose_table e).length

include p e in
theorem Entry.choice_pc (fit : l.fits) :
    (chosen (checked a)).pc = if l.table.indices = [] then base + BitVec.ofNat 64 (reportOffset false)
      else base + 92#64 := by
  rw [chosen_pc,p.count_eq e,p.next_pc fit]
  by_cases h : l.table.indices = []
  · rw [if_pos (p.inputs.valid.table.zero_length.mpr h),if_pos h,BitVec.add_assoc]
    rfl
  · rw [if_neg (mt p.inputs.valid.table.zero_length.mp h),if_neg h,BitVec.add_assoc]
    rfl

include p e in
theorem Entry.empty_ready (fit : l.fits) (empty : l.table.indices = []) :
    Ready l base fast false a (chosen (checked a)) := by
  have pc := p.choice_pc e fit
  rw [if_pos empty] at pc
  refine ⟨pc,(chosen_stack _).trans p.checked_stack,p.choose_saved,
    p.choose_zero fit empty,(chosen_live _).trans p.checked_live,?_⟩
  exact BlsCoreVerify.ARM64.Stages.Fixed.trans p.fixed (chosen_fixed _)

#print axioms chosen_count
#print axioms chosen_pc
#print axioms chosen_stack
#print axioms chosen_fixed
#print axioms chosen_live
#print axioms Entry.count_eq
#print axioms Entry.choice_pc
#print axioms Entry.empty_ready

end Crypto.BlsFastAggregateVerifyCached.ARM64.Stages
