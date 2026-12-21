import Proofs.KzgVerifyCellKzgProofBatch.RISCVShiftBack

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Shift
open Blocks (Context Installed Path)
open Crypto.RISCV64 (CPU Instruction)
open Crypto.Poly1305.RISCV64 (execute Op)

open Table (Prefix)
open Crypto.Reference.KzgCellIndices (indexValue)

open Crypto.Poly1305.RISCV64 (observations)

variable {c : Context} {l : Layout} {v : Input} {u w s t : CPU} {y : Values} {p : Prefix} {i : Nat}

open EthLib.Cryptography.Kzg (KZGCommitment CosetEvals KZGProof)
open Crypto.Kzg.G1Lincomb.RISCV64 (Events)
variable {cs : Array KZGCommitment} {es : Array CosetEvals} {ps : Array KZGProof} {log : Events}

attribute [local irreducible] args located

theorem Visit.atCopy (h : Visit c l v p y u i s) :
    AtCopy c (Shifts.slot (l.work + 8) h.fetch.index).base (Shifts.cell l v i).base
      (args (located s)) := by
  have room := h.fetch.bank.room
  obtain ⟨_,mem,pc,dst,src,_,size⟩ := h.ready
  obtain ⟨valid,inside⟩ := Shifts.source room h.fetch.bound
  obtain ⟨target,sub⟩ := Shifts.location room h.fetch.lt
  refine ⟨pc,Blocks.sameImage h.fetch.image mem,src,dst,size,valid,target,?_⟩
  exact fun q hit => Shifts.disjoint room q ⟨inside q hit.1,sub q hit.2⟩

def Copied (h : Visit c l v p y u i s) (log : Events) (t : CPU) :=
  Move c (Shifts.slot (l.work + 8) h.fetch.index).base (Shifts.cell l v i).base
    (args (located s)) log t

theorem Visit.written (h : Visit c l v p y u i s) (r : Copied h log t) :
    BatchInverse.Stored (Shifts.cell l v i) s.mem t.mem
      (BatchInverse.residue s.mem (Shifts.slot (l.work + 8) h.fetch.index).base) := by
  rw [r.written,h.ready.2.1]
  exact Totals.copy_result _ _ _ (Shifts.location h.fetch.bank.room h.fetch.lt).1 rfl

theorem Visit.frame (h : Visit c l v p y u i s) (r : Copied h log t) :
    BatchInverse.Outside (Shifts.area l v) s.mem t.mem :=
  (h.written r).frame.widen (Shifts.location h.fetch.bank.room h.fetch.lt).2

theorem Visit.back (h : Visit c l v p y u i s) (r : Copied h log t)
    (ok : Values.Valid v cs es ps y) :
    Back c l v p y u i t := by
  obtain ⟨first,_,_,_,_,num,_⟩ := h.ready
  have keep := first.trans r.keep
  have b := h.fetch.bank
  have room := b.room
  have localMem := (Shifts.held room (h.frame r)).2
  have bank : Clear.Bank l v p u t := by
    apply b.move keep
    intro off small
    exact room.localWord localMem off (by omega)
  have progress := h.fetch.progress.step room ok h.fetch.lt (h.written r)
  have installed := Blocks.keep r.path h.atCopy.image
  refine ⟨r.pc,installed,bank,progress,keep.2.2.2.1.trans h.fetch.pointer,?_⟩
  rw [r.index,num,← h.fetch.idx]
  simp

#print axioms Visit.atCopy
#print axioms Visit.written
#print axioms Visit.frame
#print axioms Visit.back
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Shift
