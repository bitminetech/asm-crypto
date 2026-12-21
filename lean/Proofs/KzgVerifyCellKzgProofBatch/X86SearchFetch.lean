import Proofs.KzgVerifyCellKzgProofBatch.X86SearchCursor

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

def entry (s : Cpu) (j : Nat) :=
  s.mem.readSize .q (s.regs.get .rsp) + BitVec.ofNat 64 (8*j)

def fetched (s : Cpu) := out .fetch (out .test s)

variable {c : Context} {s t : Cpu} {keys : Array KZGCommitment} {key : KZGCommitment} {j : Nat}

theorem Cursor.slot (h : Cursor c keys key j s) :
    Block.slot (out .test s) = entry s j := by
  obtain ⟨_,keep,mem,cur,_⟩ := h.effect
  rw [Block.slot,cur,entry,keep.1,mem,BitVec.ofNat_mul,BitVec.mul_comm (BitVec.ofNat 64 8)]

structure Fetch (c : Context) (keys : Array KZGCommitment) (key : KZGCommitment)
    (j : Nat) (s : Cpu) : Prop extends Cursor c keys key j s where
  lt : j < keys.size
  allowed : Block.Grants c .fetch (out .test s)

theorem Fetch.start (h : Fetch c keys key j s) : Block.At c .fetch (out .test s) := by
  obtain ⟨pc,keep,mem,_⟩ := h.toCursor.effect
  rw [if_pos h.lt] at pc
  exact ⟨pc,Blocks.sameImage h.image mem,keep.2.2.2.2.2.2.2.trans h.live,h.allowed⟩

theorem Fetch.effect (h : Fetch c keys key j s) :
    let u := fetched s
    u.rip = c.base + 392#64 ∧ Arrays.Keep s u ∧ u.mem = s.mem ∧
    first u = s.mem.readSize .q (entry s j) ∧ second u = second s ∧ row u = row s := by
  obtain ⟨_,k,m,_,cur,r⟩ := h.toCursor.effect
  obtain ⟨pc,keep,mem,key,ptr⟩ := Block.fetch_effect (out .test s) h.start.live
  refine ⟨?_,k.trans keep,mem.trans m,?_,key.trans cur,?_⟩
  · rw [fetched,pc,h.start.pc,BitVec.add_assoc]
    rfl
  · rw [fetched,ptr,h.toCursor.slot,m]
  · unfold fetched row
    rw [mem,keep.1,m,k.1]

theorem Fetch.paired (h : Fetch c keys key j s) (g : Fetch c keys key j t)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (same : entry s j = entry t j) :
    ∃ log, Path c s log (fetched s) ∧ Path c t log (fetched t) ∧ log.length = 5 := by
  obtain ⟨log,l,r,n⟩ := h.toCursor.paired g.toCursor stack
  have sp := h.toCursor.effect.2.1.1.trans (stack.trans g.toCursor.effect.2.1.1.symm)
  have eq := h.toCursor.slot.trans (same.trans g.toCursor.slot.symm)
  obtain ⟨suffix,u,v,m⟩ := h.start.paired g.start sp eq
  exact ⟨_,l.append u,r.append v,by rw [List.length_append,n,m]; rfl⟩

#print axioms Cursor.slot
#print axioms Fetch.start
#print axioms Fetch.effect
#print axioms Fetch.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Search
