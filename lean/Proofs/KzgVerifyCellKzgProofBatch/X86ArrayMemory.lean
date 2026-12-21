import Proofs.KzgVerifyCellKzgProofBatch.X86ArrayTrace
import Proofs.KzgVerifyCellKzgProofBatch.Columns

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 950000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Arrays

open Blocks (Context)
open Columns (install pointer stride area)
open Crypto.Kzg.BatchImages.X86_64 (listCount)
open X86
open Crypto.X86_64 (byteView byteView_write64)

variable {c : Context} {l : Layout} {v : Input} {u s : Cpu}

attribute [local irreducible] cpu withStrides withPoints withScalars

theorem Start.stores (h : Start c l v u s) :
    (byteView (cpu s).mem) =
      install true (byteView s.mem) (s.regs.get .rsp) (s.regs.get .r15) (s.mem.readSize .q (s.regs.get .rsp + 112#64)) := by
  obtain ⟨ka,ma,_,base,n⟩ := h.sizes
  obtain ⟨kb,mb,_,strideReg,endPoints⟩ := h.points
  obtain ⟨kc,mc,_,count,endScalars⟩ := h.scalars
  have last := h.finish.2.2
  simp only [last,lastMemory,mc,scalarMemory,mb,pointMemory,ma,
    kc.1,kb.1,ka.1,endScalars,endPoints,strideReg,count,n,byteView_write64,base]
  simp only [install,Crypto.HMACSHA256.ARM64.writeWords,pointer,stride,BitVec.add_assoc,
    if_true]

theorem Start.installed (h : Start c l v u s) (e : Entry l v u) :
    (byteView (cpu s).mem) =
      install true (byteView s.mem) (stack u).body (l.work + 8) (BitVec.ofNat 64 v.commitments.size) := by
  have n : listCount u = BitVec.ofNat 64 v.commitments.size := by
    simp [← e.count]
  rw [h.stores,h.passed.kept.stack,h.passed.kept.work,h.passed.kept.n,n]

theorem Start.columns (h : Start c l v u s) (e : Entry l v u) (i : Fin 11) :
    (byteView (cpu s).mem).read64 ((stack u).body + BitVec.ofNat 64 (8 * i.val)) =
      (area l v i.val).base := by
  rw [h.installed e,Columns.read _ _ _ _ _ i,Columns.location _ _ _ i.isLt]

theorem Start.empty (h : Start c l v u s) (e : Entry l v u) :
    (byteView (cpu s).mem).read64 ((stack u).body + 88#64) = 0 := by
  rw [h.installed e,Columns.zero]

#print axioms Start.stores
#print axioms Start.columns
#print axioms Start.empty
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Arrays
