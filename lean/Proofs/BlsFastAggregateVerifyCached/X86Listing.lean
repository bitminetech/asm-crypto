import Proofs.BlsFastAggregateVerifyCached.X86Route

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

open Crypto.BlsXmd.X86_64 (record rd wr)

structure Listing (l : Layout) (msg : Input l.hash l.msg) (dst : Input l.hash DST)
    (base : Address) (fast : Bool) (auth : Authority) (a : Cpu) : Prop where
  entry : Entry l msg dst base fast auth a
  table : l.table.Encoding (l.table.keyAt (memory a)) (l.table.entryAt (memory a)) (memory a)

  valid : (passed a).Valid
  target : canonical (base+1006#64) = true
  output : ∀ z, DataByte (wr l.output) z → canonical z = true ∧ auth.writable z
  length : ∀ z, DataByte (rd (l.table.list.base+16)) z → canonical z = true ∧ auth.readable z
  save : ∀ off ∈ ([288,296,304,312] : List Val), ∀ z,
    DataByte (wr ((stack a).body+off)) z → canonical z = true ∧ auth.writable z

variable (h : Listing l msg dst base fast auth a)
include h

theorem Listing.access : Wrapper.ChooseAccess auth (checked a) := by
  have pos : (stack a).body+384 = a.regs.get .rsp+8#64 := by
    change a.regs.get .rsp - 376#64 + 384#64 = _
    rw [BitVec.sub_eq_add_neg,BitVec.add_assoc,show -376#64 + 384#64 = 8#64 by decide]
  intro access hit
  simp only [chooseRows,h.entry.checked_stack,h.entry.arg_indices,h.entry.arg_output h.valid,pos,
    List.flatten_cons,List.flatten_nil,List.cons_append,List.nil_append,List.mem_cons,
    List.not_mem_nil,or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h.save 288 (by decide)
  · exact h.save 296 (by decide)
  · exact h.entry.argument
  · exact h.save 304 (by decide)
  · exact h.output
  · exact h.length

theorem Listing.path (fit : l.fits) :
    LinkedReplay (profileWrapperFamily fast base) auth (checked a)
      (record (checked a).rip choose (chooseRows (checked a))) (chosen (checked a)) := by
  have pos : canonical ((checked a).rip+970#64) = true := by
    rw [h.entry.next_pc fit,BitVec.add_assoc]
    exact h.target
  exact Wrapper.choose_linked (h.entry.next_pc fit) h.entry.checked_live
    (h.entry.image (checked a) (h.entry.frame_checked.effect l)) h.entry.code h.access pos

#print axioms Listing.access
#print axioms Listing.path

end Crypto.BlsFastAggregateVerifyCached.X86_64.Stages
