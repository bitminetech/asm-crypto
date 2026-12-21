import Proofs.KzgVerifyCellKzgProofBatch.X86SearchNext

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

open Crypto.X86_64 (byteView_write64)

def inserted (s : Cpu) := out .insert (out .test s)

def insertion (s : Cpu) (j : Nat) :=
  ((byteView s.mem).write64 (entry s j) (second s)).write64
    (s.regs.get .rsp + 88#64) (BitVec.ofNat 64 (j+1))

structure Insert (c : Context) (keys : Array KZGCommitment) (key : KZGCommitment)
    (j : Nat) (s : Cpu) : Prop extends Cursor c keys key j s where
  full : j = keys.size
  allowed : Block.Grants c .insert (out .test s)

variable {c : Context} {s t : Cpu} {keys : Array KZGCommitment} {key : KZGCommitment} {j : Nat}

theorem Insert.start (h : Insert c keys key j s) : Block.At c .insert (out .test s) := by
  obtain ⟨pc,k,m,_⟩ := h.toCursor.effect
  rw [if_neg (Nat.not_lt.mpr h.full.ge)] at pc
  exact ⟨pc,Blocks.sameImage h.image m,k.2.2.2.2.2.2.2.trans h.live,h.allowed⟩

theorem Insert.effect (h : Insert c keys key j s) :
    let u := inserted s
    u.rip = c.base + BitVec.ofNat 64 (Block.offset .publish) ∧ Arrays.Keep s u ∧
    (byteView u.mem) = insertion s j ∧ second u = second s := by
  obtain ⟨_,k,m,cur,q,r⟩ := h.toCursor.effect
  obtain ⟨pc,keep,mem,key⟩ := Block.insert_effect (out .test s) h.start.live
  refine ⟨?_,k.trans keep,?_,key.trans q⟩
  · rw [inserted,pc,h.start.pc,BitVec.add_assoc]
    rfl
  · rw [inserted,mem,byteView_write64,byteView_write64,h.toCursor.slot,k.1,cur,q,m,insertion,BitVec.ofNat_add]
    rfl

theorem Insert.paired (h : Insert c keys key j s) (g : Insert c keys key j t)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (same : entry s j = entry t j) :
    ∃ log, Path c s log (inserted s) ∧ Path c t log (inserted t) ∧ log.length = 7 := by
  obtain ⟨log,l,r,n⟩ := h.toCursor.paired g.toCursor stack
  have sp := h.toCursor.effect.2.1.1.trans (stack.trans g.toCursor.effect.2.1.1.symm)
  have eq := h.toCursor.slot.trans (same.trans g.toCursor.slot.symm)
  obtain ⟨suffix,u,v,m⟩ := h.start.paired g.start sp eq
  exact ⟨_,l.append u,r.append v,by rw [List.length_append,n,m]; rfl⟩

#print axioms Insert.start
#print axioms Insert.effect
#print axioms Insert.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Search
