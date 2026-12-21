import Proofs.KzgVerifyCellKzgProofBatch.X86SearchEffect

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

open Crypto.X86_64 (byteView_write64 byteView_read64)

def reset (s : Cpu) := out .reset s

variable {c : Context} {s t : Cpu} {keys : Array KZGCommitment} {key : KZGCommitment}

theorem Block.At.reset_effect (h : Block.At c .reset s) :
    let u := reset s
    u.rip = c.base + BitVec.ofNat 64 (Block.offset .test) ∧ Arrays.Keep s u ∧
    (byteView u.mem) = SearchSlots.step (byteView s.mem) (s.regs.get .rsp) 0 ∧
    second u = second s + s.regs.get .rbp ∧ row u = row s := by
  obtain ⟨pc,keep,mem,r⟩ := Block.reset_effect s h.live
  refine ⟨?_,keep,?_,r,?_⟩
  · rw [reset,pc,h.pc,BitVec.add_assoc]
    rfl
  · rw [reset,mem,byteView_write64]
    rfl
  · rw [reset,row,row,keep.1,mem,byteView_read64,byteView_read64,byteView_write64]
    exact SearchSlots.preserved (byteView s.mem) (s.regs.get .rsp) 0 104#64 (by decide)

theorem Block.At.zero (h : Block.At c .reset s) :
    (byteView (reset s).mem) = SearchSlots.step (byteView s.mem) ((reset s).regs.get .rsp) 0 := by
  rw [h.reset_effect.2.1.1]
  exact h.reset_effect.2.2.1

theorem Block.At.paired_reset (h : Block.At c .reset s) (g : Block.At c .reset t)
    (stack : s.regs.get .rsp = t.regs.get .rsp) :
    ∃ log, Path c s log (reset s) ∧ Path c t log (reset t) ∧ log.length = 2 :=
  h.paired g stack trivial

structure Run (c : Context) (keys : Array KZGCommitment) (key : KZGCommitment) (s : Cpu) : Prop where
  start : Block.At c .reset s
  walk : Walk c keys key (reset s)

def done (keys : Array KZGCommitment) (key : KZGCommitment) (s : Cpu) :=
  searched keys key (reset s)

theorem Run.effect (h : Run c keys key s) :
    let u := done keys key s
    u.rip = c.base + 554#64 ∧ Arrays.Keep s u ∧
    (byteView u.mem) = changes (byteView s.mem) (reset s) keys key ∧
    second u = second s + s.regs.get .rbp := by
  obtain ⟨pc,k,m,q⟩ := h.walk.effect h.start.zero
  exact ⟨pc,h.start.reset_effect.2.1.trans k,m,q.trans h.start.reset_effect.2.2.2.1⟩

theorem Run.paired (h : Run c keys key s) (g : Run c keys key t)
    (pub : Public keys (reset s) (reset t)) :
    ∃ log, Path c s log (done keys key s) ∧ Path c t log (done keys key t) ∧
      log.length = 2 + cost keys key := by
  have stack := h.start.reset_effect.2.1.1.symm.trans (pub.stack.trans g.start.reset_effect.2.1.1)
  obtain ⟨log,l,r,n⟩ := h.start.paired_reset g.start stack
  obtain ⟨trace,left,right,m⟩ := h.walk.paired g.walk pub l r
  exact ⟨_,left,right,by rw [m,n]⟩

#print axioms Block.At.reset_effect
#print axioms Run.effect
#print axioms Run.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Search
