import Proofs.KzgVerifyCellKzgProofBatch.ARMSearchNext

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Search

open Blocks (Context Installed Path)
open EthLib.Cryptography.Kzg (KZGCommitment)
open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Block (out cursor row slot)

def inserted (s : State) := out .insert (out .test s)

def insertion (s : State) (j : Nat) :=
  (s.mem.write64 (entry s j) (second s)).write64
    (s.sp + 88#64) (BitVec.ofNat 64 (j+1))

structure Insert (c : Context) (keys : Array KZGCommitment) (key : KZGCommitment)
    (j : Nat) (s : State) : Prop extends Cursor c keys key j s where
  full : j = keys.size
  table : s.mem.canRead s.sp 8 = true
  ptr : s.mem.canWrite (entry s j) 8 = true
  size : s.mem.canWrite (s.sp + 88#64) 8 = true

variable {c : Context} {s t : State} {keys : Array KZGCommitment} {key : KZGCommitment} {j : Nat}

theorem Insert.start (h : Insert c keys key j s) : Block.At c .insert (out .test s) := by
  obtain ⟨pc,k,m,_⟩ := h.toCursor.effect
  rw [if_neg (Nat.not_lt.mpr h.full.ge)] at pc
  refine ⟨pc,Blocks.sameImage h.image m,k.2.2.2.2.2.2.2.2.2.trans h.live,?_,?_⟩
  · simpa only [State.spAligned,k.1] using h.aligned
  · rw [Block.Permitted,h.toCursor.slot,k.1,m]
    exact ⟨h.table,h.ptr,h.size⟩

theorem Insert.effect (h : Insert c keys key j s) :
    let u := inserted s
    u.pc = c.base + BitVec.ofNat 64 (Block.offset .publish) ∧ Arrays.Keep s u ∧
    u.mem = insertion s j ∧ second u = second s ∧ row u = row s := by
  obtain ⟨_,k,m,cur,q,r⟩ := h.toCursor.effect
  obtain ⟨pc,keep,mem,key,idx⟩ := Block.insert_effect (out .test s) h.start.aligned h.start.rights.1 h.start.rights.2.1 h.start.rights.2.2
  refine ⟨?_,k.trans keep,?_,key.trans q,idx.trans r⟩
  · rw [inserted,pc,h.start.pc,BitVec.add_assoc]
    rfl
  · rw [inserted,mem,h.toCursor.slot,k.1,cur,q,m,insertion,BitVec.ofNat_add]
    rfl

theorem Insert.paired (h : Insert c keys key j s) (g : Insert c keys key j t)
    (stack : s.sp = t.sp) (same : entry s j = entry t j) :
    ∃ log, Path c s log (inserted s) ∧ Path c t log (inserted t) ∧ log.length = 8 := by
  obtain ⟨log,l,r,n⟩ := h.toCursor.paired g.toCursor stack
  have sp := h.toCursor.effect.2.1.1.trans (stack.trans g.toCursor.effect.2.1.1.symm)
  have eq := h.toCursor.slot.trans (same.trans g.toCursor.slot.symm)
  obtain ⟨suffix,u,v,m⟩ := h.start.paired g.start sp eq (h.effect.1.trans g.effect.1.symm)
  exact ⟨_,l.append u,r.append v,by rw [List.length_append,n,m]; rfl⟩

#print axioms Insert.start
#print axioms Insert.effect
#print axioms Insert.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Search
