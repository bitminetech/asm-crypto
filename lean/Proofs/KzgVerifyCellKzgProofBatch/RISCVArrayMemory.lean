import Proofs.KzgVerifyCellKzgProofBatch.RISCVArrayTrace
import Proofs.KzgVerifyCellKzgProofBatch.Columns

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 950000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Arrays

open Blocks (Context)
open Columns (install pointer stride area)
open Crypto.Kzg.BatchImages.RISCV64 (listCount)
open Crypto.RISCV64 (CPU)

variable {c : Context} {l : Layout} {v : Input} {u s : CPU}

attribute [local irreducible] cpu withStrides withPoints withScalars

theorem Start.stores (h : Start c l v u s) :
    (cpu s).mem =
      install false s.mem (s.reg 2) (s.reg 22) (s.reg 24) := by
  obtain ⟨ka,ma,_,base,first,second,mul⟩ := h.sizes
  obtain ⟨kb,mb,_,strideReg,endPoints⟩ := h.points
  obtain ⟨kc,mc,_,endScalars⟩ := h.scalars
  have last := h.finish.2.2.2
  simp only [last,lastMemory,mc,scalarMemory,mb,pointMemory,ma,
    kc.1,kb.1,ka.1,endScalars,endPoints,strideReg,kc.2.2.2.2.2.2.2.2,kb.2.2.2.2.2.2.2.2,ka.2.2.2.2.2.2.2.2,
    first,second,mul,base]
  rw [BitVec.mul_comm 144#64,BitVec.mul_comm 2160#64,BitVec.add_comm 278528#64]
  have shift : (s.reg 24 <<< 3) = s.reg 24 * 8#64 := BitVec.shiftLeft_eq_mul_twoPow _ _
  rw [shift]
  simp only [install,Crypto.HMACSHA256.ARM64.writeWords,pointer,stride,BitVec.add_assoc,
    Bool.false_eq_true,if_false]

theorem Start.installed (h : Start c l v u s) (e : Entry l v u) :
    (cpu s).mem =
      install false s.mem (stack u).body (l.work + 8) (BitVec.ofNat 64 v.commitments.size) := by
  have n : listCount u = BitVec.ofNat 64 v.commitments.size := by
    simp [← e.count]
  rw [h.stores,h.passed.kept.stack,h.passed.kept.work,h.passed.kept.n,n]

theorem Start.columns (h : Start c l v u s) (e : Entry l v u) (i : Fin 11) :
    (cpu s).mem.read64 ((stack u).body + BitVec.ofNat 64 (8 * i.val)) =
      (area l v i.val).base := by
  rw [h.installed e,Columns.read _ _ _ _ _ i,Columns.location _ _ _ i.isLt]

theorem Start.empty (h : Start c l v u s) (e : Entry l v u) :
    (cpu s).mem.read64 ((stack u).body + 88#64) = 0 := by
  rw [h.installed e,Columns.zero]

#print axioms Start.stores
#print axioms Start.columns
#print axioms Start.empty
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Arrays
