import Proofs.BlsFastAggregateVerifyCached.X86Probe
import Proofs.BlsFastAggregateVerifyCached.X86HitReplay
import Proofs.BlsFastAggregateVerifyCached.X86HitJump
import Proofs.BlsFastAggregateVerifyCached.Rejected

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

structure Resolved (l : Layout) (msg : Input l.hash l.msg) (base : Address)
    (a : Cpu) (n i left : Nat) (keys : KeyTable) (c : Cache)
    (p : G1 Fp) (t : Cpu) : Prop where
  pos : t.rip = if keyRejected keys i then base+1006#64 else base+861#64
  resident : Resident l msg a (n+1) left t
  entry : t.regs.get .r15 = (l.table.slot i).base
  data : SumState l (stack a) (memory a) keys (updated keys c i) p (memory t)

variable (h : CompareAccess l msg dst base fast auth a) (g : LoopTop l msg base a keys n (i::tail) point c s) (ok : i < l.table.count)
  (z : AtProbe l msg base a n i (i::tail).length keys c s t) (used : (c i).hit (keys i)) (valid : ValidCache l.table.count c)

include z used in
theorem AtProbe.hit_site : t.rip = base+526#64 := by rw [z.pos,if_pos used]

include z g ok in
theorem AtProbe.tag_value : tag t = (c i).status := by
  have e := g.data.table.slot i ok
  rw [← z.mem] at e
  rw [tag,z.entry,byteView_read64]
  exact congrArg BlsKeyCacheFill.Entry.status e

include z g ok used valid in
theorem AtProbe.hit_pc :
    (onHit t).rip = if keyRejected keys i then base+1006#64 else base+536#64 := by
  simp only [onHit,z.tag_value g ok,z.hit_site used,hit_rejected valid ok used,BitVec.add_assoc]
  split <;> rfl

include z g ok h used in
theorem AtProbe.hit_path : Traverse fast base auth t (record t.rip hitGate (statusRows t)) (onHit t) := by
  have grant := h.readTag i ⟨Table.member_of_drop g.progress,ok⟩
  have effect := g.data.effect
  rw [← z.mem] at effect
  apply Traverse.wrapper
  apply Wrapper.hit_linked (z.hit_site used) z.resident.live (h.entry.image t effect) h.entry.code
  · intro d member
    simp [statusRows,z.entry] at member
    subst d
    exact grant
  · rw [z.hit_site used,BitVec.add_assoc]
    exact (h.entry.code.code 1006 (by cases fast <;> decide +kernel)).1

include z in
theorem AtProbe.hit_resident :
    Resident l msg a (n+1) (i::tail).length (onHit t) := by
  have r := z.resident
  exact r.transfer ⟨rfl,r.live,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def hitResult (base : Address) (bad : Bool) (t : Cpu) :=
  if bad then onHit t else {(onHit t) with rip := base+861#64}

include z g ok used valid in
theorem AtProbe.resolved :
    Resolved l msg base a n i (i::tail).length keys c point (hitResult base (keyRejected keys i) t) := by
  have pos := z.hit_pc g ok used valid
  have r := z.hit_resident
  have d := g.data
  rw [← z.mem] at d
  have entry : (onHit t).regs.get .r15 = (l.table.slot i).base := z.entry
  unfold hitResult
  have updated : SumState l (stack a) (memory a) keys (updated keys c i) point (memory t) := by
    rw [updated_hit used];exact d
  split
  · rename_i bad
    refine ⟨?_,r,entry,updated⟩
    rw [if_pos bad] at pos ⊢
    exact pos
  · refine ⟨?_,?_,entry,updated⟩
    · split <;> first | rfl | contradiction
    · exact r.transfer ⟨rfl,r.live,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

#print axioms AtProbe.hit_site
#print axioms AtProbe.tag_value
#print axioms AtProbe.hit_pc
#print axioms AtProbe.hit_path
#print axioms AtProbe.hit_resident
#print axioms AtProbe.resolved

end Crypto.BlsFastAggregateVerifyCached.X86_64.Stages
