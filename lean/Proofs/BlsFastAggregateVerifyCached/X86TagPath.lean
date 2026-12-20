import Proofs.BlsFastAggregateVerifyCached.X86AtSlot
import Proofs.BlsFastAggregateVerifyCached.X86StatusReplay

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
open Crypto.X86_64 (byteView_read64)

structure ProbeAccess (l : Layout) (msg : Input l.hash l.msg) (dst : Input l.hash DST)
    (base : Address) (fast : Bool) (auth : Authority) (a : Cpu) : Prop extends LocateAccess l msg dst base fast auth a where
  readTag : ∀ i, l.table.reads i →
    Granted auth (rd (l.table.slot i).base)

structure AtTag (l : Layout) (msg : Input l.hash l.msg) (base : Address)
    (a : Cpu) (n i left : Nat) (c : Cache) (s t : Cpu) : Prop where
  pos : t.rip = if (c i).status = 0#64 then base+541#64 else base+410#64
  resident : Resident l msg a (n+1) left t
  input : t.regs.get .r14 = (l.table.input i).base
  entry : t.regs.get .r15 = (l.table.slot i).base
  mem : memory t = memory s

variable (h : ProbeAccess l msg dst base fast auth a) (g : LoopTop l msg base a keys n (i::tail) point c s) (ok : i < l.table.count)
    (z : AtSlot l msg base a n i (i::tail).length s t)

include g z ok in
theorem AtSlot.tag_value : tag t = (c i).status := by
  have e := g.data.table.slot i ok
  rw [← z.mem] at e
  rw [tag,z.entry,byteView_read64]
  exact congrArg BlsKeyCacheFill.Entry.status e

include g z ok in
theorem AtSlot.tag_pc :
    (tagged t).rip = if (c i).status = 0#64 then base+541#64 else base+410#64 := by
  simp only [tagged,z.tag_value g ok,z.pos,BitVec.add_assoc]
  split <;> rfl

include g z ok in
theorem AtSlot.result :
    AtTag l msg base a n i (i::tail).length c s (tagged t) := by
  have r := z.resident

  exact ⟨z.tag_pc g ok,r.transfer ⟨rfl,r.live,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,z.input,z.entry,z.mem⟩

include g z ok h in
theorem AtSlot.path : Traverse fast base auth t (record t.rip statusGate (statusRows t)) (tagged t) := by
  have grant := h.readTag i ⟨Table.member_of_drop g.progress,ok⟩
  have effect := g.data.effect
  rw [← z.mem] at effect
  apply Traverse.wrapper
  apply Wrapper.status_linked z.pos z.resident.live (h.entry.image t effect) h.entry.code
  · intro d member
    simp [statusRows,z.entry] at member
    subst d
    exact grant
  · rw [z.pos,BitVec.add_assoc]
    exact (h.entry.code.code 541 (by cases fast <;> decide +kernel)).1

#print axioms AtSlot.tag_value
#print axioms AtSlot.tag_pc
#print axioms AtSlot.result
#print axioms AtSlot.path

end Crypto.BlsFastAggregateVerifyCached.X86_64.Stages
