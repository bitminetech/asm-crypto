import Proofs.KzgVerifyCellKzgProofBatch.X86SearchGrants

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Search

open Blocks (Context Installed)
open EthLib.Cryptography.Kzg (KZGCommitment)
open X86
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.X86_64 (byteView)
open Block (out cursor row slot)

open Crypto.Kzg.BatchImages.X86_64 (record rd)
open Block (destination Allowed offset ops)

def CanFetch (c : Context) (sp p : Val) :=
  Permitted c.auth (record (c.base + 384#64) (ops .fetch) [[rd sp],[rd p]])

def CanInsert (c : Context) (sp p : Val) :=
  Permitted c.auth (record (c.base + 518#64) (ops .insert)
    [[rd sp],[⟨true,p,8⟩],[],[⟨true,sp+88#64,8⟩]])

structure Access (c : Context) (keys : Array KZGCommitment) (s : Cpu) : Prop where
  back : canonical (c.base + 368#64) = true
  found : canonical (c.base + 535#64) = true
  test : Allowed c .test s
  advance : Allowed c .advance s
  fetch : ∀ i < keys.size, CanFetch c (s.regs.get .rsp) (entry s i)
  compare : ∀ i < keys.size, CompareAllowed c (pointer s i) (second s)
  insert : CanInsert c (s.regs.get .rsp) (entry s keys.size)
  publish : Allowed c .publish s

structure Ready (c : Context) (keys : Array KZGCommitment) (key : KZGCommitment)
    (j : Nat) (s : Cpu) : Prop where
  atTest : Cursor c keys key j s
  data : Contents keys key s
  access : Access c keys s

variable {c : Context} {s : Cpu} {keys : Array KZGCommitment} {key : KZGCommitment} {j : Nat}

theorem Ready.fetch (h : Ready c keys key j s) (lt : j < keys.size) : Fetch c keys key j s := by
  obtain ⟨pc,k,_⟩ := h.atTest.effect
  rw [if_pos lt] at pc
  refine ⟨h.atTest,lt,Block.grants .fetch pc (k.2.2.2.2.2.2.2.trans h.atTest.live) trivial ?_⟩
  rw [Allowed,Block.accesses,h.atTest.slot,k.1]
  exact h.access.fetch j lt

theorem Ready.visit (h : Ready c keys key j s) (lt : j < keys.size) : Visit c keys key j s := by
  have f := h.fetch lt
  obtain ⟨pc,k,_,p,q,_⟩ := f.effect
  refine ⟨f,(h.data.keysAt j lt).bytes,h.data.current.bytes,h.access.found,?_⟩
  apply compare_rights pc (k.2.2.2.2.2.2.2.trans h.atTest.live) h.access.found
  rw [p,q]
  exact h.access.compare j lt

theorem Ready.miss (h : Ready c keys key j s) (lt : j < Lookup.position keys key) :
    Miss c keys key j s := by
  have v := h.visit (lt_of_lt_of_le lt (Lookup.bound _ _))
  obtain ⟨pc,k,_⟩ := v.effect
  rw [if_neg lt.ne] at pc
  refine ⟨v,lt.ne,Block.grants .advance pc (k.2.2.2.2.2.2.2.trans v.live) ?_ ?_,h.access.back⟩
  · rw [Block.Target,pc,BitVec.add_assoc]
    exact h.access.back
  · simp only [Allowed,Block.accesses,Block.addr,k.1]
    exact h.access.advance

theorem Ready.access_after (h : Ready c keys key j s) (a : Miss c keys key j s) :
    Access c keys (advanced s) := by
  obtain ⟨_,k,_,q,_⟩ := a.effect
  refine ⟨h.access.back,h.access.found,?_,?_,?_,?_,?_,?_⟩
  · simp only [Allowed,Block.accesses,Block.addr,k.1]
    exact h.access.test
  · simp only [Allowed,Block.accesses,Block.addr,k.1]
    exact h.access.advance
  · intro i lt
    rw [k.1,(a.addresses i).1]
    exact h.access.fetch i lt
  · intro i lt
    rw [q,a.pointer_eq i (h.data.outside i lt.le)]
    exact h.access.compare i lt
  · rw [k.1,(a.addresses _).1]
    exact h.access.insert
  · simp only [Allowed,Block.accesses,Block.addr,k.1,(a.addresses j).2]
    exact h.access.publish

#print axioms Ready.miss
#print axioms Ready.access_after
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Search
