import Proofs.KzgVerifyCellKzgProofBatch.X86PacketVector

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 28000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Packing
open X86 Crypto.Baseline
open Blocks (Context Installed)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open Crypto.ChaCha20.X86_64 (execute accessed)
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open Sum.VectorCopy (Walk)
open Crypto.Kzg.ShiftVals.X86_64
open private copyPair copy_pair_memory from Proofs.KzgShiftVals.X86Copy

open Sum

theorem trace_append (xs ys : List Instr) (s : Cpu) :
    VectorCopy.trace (xs ++ ys) s = VectorCopy.trace xs s ++ VectorCopy.trace ys (execute xs s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons i xs ih =>
    rw [List.cons_append,VectorCopy.trace,VectorCopy.trace,List.cons_append,ih]
    rfl

theorem vector_trace (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (key : s.regs.get .rbx = t.regs.get .rbx)
    (base : s.regs.get .r12 = t.regs.get .r12) (n : Nat) :
    VectorCopy.trace (moves n) s = VectorCopy.trace (moves n) t ∧
    (VectorCopy.trace (moves n) s).length = 2*n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨p,a,alive,_,_⟩ := vectors_regs s ls n
    obtain ⟨q,b,other,_,_⟩ := vectors_regs t lt n
    have same := pair_trace n _ _ alive other (a.trans (by rw [pc,b]))
      (p.2.1.trans (key.trans q.2.1.symm)) (p.2.2.2.1.trans (base.trans q.2.2.2.1.symm))
    rw [moves,trace_append,trace_append]
    refine ⟨congrArg₂ List.append ih.1 same,?_⟩
    rw [List.length_append,ih.2,Nat.mul_succ]
    rfl

structure VectorSite (c : Context) (s : Cpu) : Prop where
  pc : s.rip = c.base + 1879#64
  live : s.ms = none
  image : Installed c s
  ready : VectorCopy.Ready c s (moves 18)
  separate : Separate (src s) (dst s) 36

variable {s t : Cpu} {c : Context}

theorem VectorSite.run (h : VectorSite c s) :
    Walk c s (VectorCopy.trace (moves 18) s) (vectors s 18) ∧ Installed c (vectors s 18) :=
  VectorCopy.replay (off := 1879) (moves_linked c.adx) h.pc h.image h.ready

theorem VectorSite.result (h : VectorSite c s) :
    let t := vectors s 18
    byteView t.mem = copyWords (byteView s.mem) (dst s) (src s) 36 ∧
    t.rip = c.base + 2203#64 ∧ Arrays.Keep s t ∧ t.ms = none := by
  obtain ⟨keep,pc,live,_,_⟩ := vectors_regs s h.live 18
  refine ⟨vectors_memory s h.live h.separate 18 le_rfl,?_,keep,live⟩
  rw [pc,h.pc,BitVec.add_assoc]
  rfl

theorem VectorSite.paired (h : VectorSite c s) (g : VectorSite c t)
    (key : s.regs.get .rbx = t.regs.get .rbx) (base : s.regs.get .r12 = t.regs.get .r12) :
    VectorCopy.trace (moves 18) s = VectorCopy.trace (moves 18) t ∧
    (VectorCopy.trace (moves 18) s).length = 36 :=
  vector_trace s t h.live g.live (h.pc.trans g.pc.symm) key base 18

#print axioms trace_append
#print axioms vector_trace
#print axioms VectorSite.run
#print axioms VectorSite.result
#print axioms VectorSite.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Packing
