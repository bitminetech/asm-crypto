import Proofs.BlsFastAggregateVerifyCached.X86Prefix

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsXmd.X86_64 (rd)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.BlsFastAggregateVerifyCached.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : Cpu} {fast : Bool} {auth right : Authority}

attribute [local irreducible] start checked


variable {keys : KeyTable} {old : Cache}


theorem chosen_count (s : Cpu) : count s = (memory (chosen s)).read64
    (s.regs.get .rsi+16#64) := Crypto.X86_64.byteView_read64 _ _

theorem chosen_pc (s : Cpu) :
    (chosen s).rip = if count s = 0#64 then s.rip + 970#64 else s.rip + 62#64 := rfl

theorem chosen_stack (s : Cpu) : (chosen s).regs.get .rsp = s.regs.get .rsp := by
  simp (config := {decide := true}) [chosen,Regs.get_set_ne]

theorem chosen_live (s : Cpu) : (chosen s).ms = s.ms := rfl

variable (p : Entry l msg dst base fast auth a) (valid : (passed a).Valid) (e : l.table.Encoding keys old (memory a))

include p valid e in
theorem Entry.count_eq : count (checked a) = BitVec.ofNat 64 l.table.indices.length := by
  rw [chosen_count,p.arg_indices]
  exact (p.choose_table valid e).length

include p valid e in
theorem Entry.choice_pc (fit : l.fits) :
    (chosen (checked a)).rip = if l.table.indices = [] then base + BitVec.ofNat 64 (reportOffset false)
      else base + 98#64 := by
  rw [chosen_pc,p.count_eq valid e,p.next_pc fit]
  by_cases h : l.table.indices = []
  · rw [if_pos (p.inputs.valid.table.zero_length.mpr h),if_pos h,BitVec.add_assoc]
    rfl
  · rw [if_neg (mt p.inputs.valid.table.zero_length.mp h),if_neg h,BitVec.add_assoc]
    rfl

include p valid e in
theorem Entry.empty_ready (fit : l.fits) (empty : l.table.indices = []) :
    Ready l base false a (chosen (checked a)) := by
  have pc := p.choice_pc valid e fit
  rw [if_pos empty] at pc
  refine ⟨pc,(chosen_stack _).trans p.checked_stack,p.choose_saved valid,
    p.choose_zero valid fit empty,(chosen_live _).trans p.checked_live⟩

#print axioms chosen_count
#print axioms chosen_pc
#print axioms chosen_stack
#print axioms chosen_live
#print axioms Entry.count_eq
#print axioms Entry.choice_pc
#print axioms Entry.empty_ready

end Crypto.BlsFastAggregateVerifyCached.X86_64.Stages
