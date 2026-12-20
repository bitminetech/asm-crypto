import Proofs.BlsFastAggregateVerifyCached.X86Committed
import Proofs.BlsFastAggregateVerifyCached.X86PublishReplay
import Proofs.BlsFastAggregateVerifyCached.X86PublishTrace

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


open EthLib.Cryptography.Bls (G1 Fp)
open Crypto.BlsXmd.X86_64 (rd Granted record)

variable {keys : KeyTable} {c d : Cache} {n i j : Nat} {tail : List Nat} {point : G1 Fp}

open Publish (commit commit_path commitTrace store_public store_bound StoreAccess)
open Crypto.BlsKeyCacheFill (Buffers)
open Crypto.BlsKeyCacheFill.X86_64 (CopyRights)
open Crypto.BlsG1Add.Standard.X86_64 (WriteWord)

structure WriteAccess (l : Layout) (msg : Input l.hash l.msg) (dst : Input l.hash DST)
    (base : Val) (fast : Bool) (auth : Authority) (a : Cpu) : Prop
    extends CallAccess l msg dst base fast auth a where
  key : ∀ i, l.table.reads i → CopyRights auth ((l.table.slot i).base+8#64) (l.table.input i).base 6
  point : ∀ i, l.table.reads i →
    CopyRights auth ((l.table.slot i).base+56#64) (temporary (stack a)).base 12
  tag : ∀ i, l.table.reads i → WriteWord auth (l.table.slot i).base

variable (h : WriteAccess l msg dst base fast auth a) (hi : l.table.reads i)
  (z : Validated l msg base a n i j keys c point t)

include h in
theorem WriteAccess.targets :
    canonical (base+849#64) = true ∧ canonical (base+861#64) = true ∧ canonical (base+1006#64) = true :=
  ⟨(h.entry.code.code 849 (by cases fast <;> decide +kernel)).1,
   (h.entry.code.code 861 (by cases fast <;> decide +kernel)).1,
   (h.entry.code.code 1006 (by cases fast <;> decide +kernel)).1⟩

include z hi h in
theorem Validated.buffers :
    Buffers (t.regs.get .r15 + 8#64) (t.regs.get .r14) 6 ∧
    Buffers (t.regs.get .r15 + 56#64) (t.regs.get .rsp + 144#64) 12 := by
  rw [z.entry,z.input,z.resident.sp]
  have room := h.entry.inputs.writes hi
  exact ⟨room.key,room.point⟩

include z hi h in
theorem Validated.publish :
    LinkedReplay (profileWrapperFamily fast base) auth t (commitTrace t) (commit t) := by
  have g : StoreAccess auth t := by
    constructor
    · rw [z.entry,z.input];exact h.key i hi
    · rw [z.entry,z.resident.sp];exact h.point i hi
    · rw [z.entry];exact h.tag i hi
  obtain ⟨bad,done,reject⟩ := h.targets
  have buf := z.buffers h hi
  exact commit_path t (h.entry.image t z.data.effect) h.entry.code z.pc z.resident.live
    bad done reject g buf.1 buf.2

include z hi h in
theorem Validated.published (miss : ¬(c i).hit (keys i)) :
    Resolved l msg base a n i j keys c point (commit t) :=
  z.committed h.entry.inputs hi miss h.targets.1 h.targets.2.2 h.targets.2.1 (z.publish h hi)

include z hi h in
theorem Validated.write_pair {y : Cpu} (q : WriteAccess l msg dst base fast right b)
    (other : Validated l msg base b n i j keys d point y)
    (miss : ¬(c i).hit (keys i)) (cold : ¬(d i).hit (keys i))
    (same : a.regs.get .rsp = b.regs.get .rsp) :
    ∃ s' t' e, List.length e ≤ 82 ∧
      Traverse fast base auth t e s' ∧ Traverse fast base right y e t' ∧
      Resolved l msg base a n i j keys c point s' ∧ Resolved l msg base b n i j keys d point t' := by
  have sp : (stack a).body = (stack b).body := by simp only [Stack.body,stack,same]
  have buf := z.buffers h hi
  have eq : commitTrace t = commitTrace y :=
    store_public z.resident.live other.resident.live (by rw [z.pc,BitVec.add_assoc];exact h.targets.1)
      (by rw [other.pc,BitVec.add_assoc];exact q.targets.1) (z.pc.trans other.pc.symm)
      (z.entry.trans other.entry.symm) (z.input.trans other.input.symm)
      (z.resident.sp.trans (sp.trans other.resident.sp.symm)) (z.status.trans other.status.symm) buf.1 buf.2
  refine ⟨_,_,_,store_bound _,.wrapper (z.publish h hi),?_,z.published h hi miss,other.published q hi cold⟩
  rw [eq]
  exact .wrapper (other.publish q hi)

#print axioms WriteAccess.targets
#print axioms Validated.buffers
#print axioms Validated.publish
#print axioms Validated.published
#print axioms Validated.write_pair

end Crypto.BlsFastAggregateVerifyCached.X86_64.Stages
