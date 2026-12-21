import Proofs.KzgVerifyCellKzgProofBatch.RISCVSearchCursor

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Search

open Blocks (Context Installed Path)
open EthLib.Cryptography.Kzg (KZGCommitment)
open Crypto.RISCV64 (CPU)
open Block (out cursor row slot)

def entry (s : CPU) (j : Nat) :=
  s.mem.read64 (s.reg 2) + BitVec.ofNat 64 (8*j)

def fetched (s : CPU) := out .fetch (out .test s)

variable {c : Context} {s t : CPU} {keys : Array KZGCommitment} {key : KZGCommitment} {j : Nat}

theorem Cursor.slot (h : Cursor c keys key j s) :
    Block.slot (out .test s) = entry s j := by
  obtain ⟨_,keep,mem,cur,_⟩ := h.effect
  rw [Block.slot,cur,entry,keep.1,mem,BitVec.ofNat_mul,BitVec.mul_comm (BitVec.ofNat 64 8)]
  exact congrArg _ (BitVec.shiftLeft_eq_mul_twoPow _ _)

structure Fetch (c : Context) (keys : Array KZGCommitment) (key : KZGCommitment)
    (j : Nat) (s : CPU) : Prop extends Cursor c keys key j s where
  lt : j < keys.size
  allowed : Block.Grants c .fetch (out .test s)

theorem Fetch.start (h : Fetch c keys key j s) : Block.At c .fetch (out .test s) := by
  obtain ⟨pc,keep,mem,_⟩ := h.toCursor.effect
  rw [if_pos h.lt] at pc
  exact ⟨pc,Blocks.sameImage h.image mem,h.allowed⟩

theorem Fetch.effect (h : Fetch c keys key j s) :
    let u := fetched s
    u.pc = c.base + 270#64 ∧ Arrays.Keep s u ∧ u.mem = s.mem ∧
    first u = s.mem.read64 (entry s j) ∧ second u = second s ∧ row u = row s := by
  obtain ⟨_,k,m,_,cur,r⟩ := h.toCursor.effect
  obtain ⟨pc,keep,mem,key,idx,ptr⟩ := Block.fetch_effect (out .test s)
  refine ⟨?_,k.trans keep,mem.trans m,?_,key.trans cur,idx.trans r⟩
  · rw [fetched,pc,h.start.pc,BitVec.add_assoc]
    rfl
  · rw [fetched,ptr,h.toCursor.slot,m]

theorem Fetch.paired (h : Fetch c keys key j s) (g : Fetch c keys key j t)
    (stack : s.reg 2 = t.reg 2) (same : entry s j = entry t j) :
    ∃ log, Path c s log (fetched s) ∧ Path c t log (fetched t) ∧ log.length = 7 := by
  obtain ⟨log,l,r,n⟩ := h.toCursor.paired g.toCursor stack
  have sp := h.toCursor.effect.2.1.1.trans (stack.trans g.toCursor.effect.2.1.1.symm)
  have eq := h.toCursor.slot.trans (same.trans g.toCursor.slot.symm)
  obtain ⟨suffix,u,v,m⟩ := h.start.paired g.start sp eq
  exact ⟨_,l.append u,r.append v,by rw [List.length_append,n,m]; rfl⟩

#print axioms Cursor.slot
#print axioms Fetch.start
#print axioms Fetch.effect
#print axioms Fetch.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Search
