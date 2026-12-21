import Proofs.KzgVerifyCellKzgProofBatch.X86ShiftBack

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Shift
open Blocks (Context Installed)
open X86
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.ChaCha20.X86_64 (execute)

open Table (Prefix)
open Crypto.Reference.KzgCellIndices (indexValue)

open Crypto.HMACSHA256.X86_64 (rangeEvents)

variable {c : Context} {l : Layout} {v : Input} {u w s t : Cpu} {y : Values} {p : Prefix} {i : Nat}

open EthLib.Cryptography.Kzg (KZGCommitment CosetEvals KZGProof)
open Crypto.Kzg.G1Lincomb.X86_64 (Events)
variable {cs : Array KZGCommitment} {es : Array CosetEvals} {ps : Array KZGProof} {log : Events}

attribute [local irreducible] args located

theorem Visit.atCopy (h : Visit c l v p y u i s) :
    AtCopy c (Shifts.slot (l.work + 8) h.fetch.index).base (Shifts.cell l v i).base
      (args (located s)) := by
  have room := h.fetch.bank.room
  obtain ⟨_,mem,pc,dst,src,_⟩ := h.ready
  obtain ⟨valid,inside⟩ := Shifts.source room h.fetch.bound
  obtain ⟨target,sub⟩ := Shifts.location room h.fetch.lt
  refine ⟨pc,Blocks.sameImage h.fetch.image mem,src,dst,valid,target,?_⟩
  exact fun q hit => Shifts.disjoint room q ⟨inside q hit.1,sub q hit.2⟩

def Copied (h : Visit c l v p y u i s) (log : Events) (t : Cpu) :=
  Move c (Shifts.slot (l.work + 8) h.fetch.index).base (Shifts.cell l v i).base
    (args (located s)) log t

theorem Visit.written (h : Visit c l v p y u i s) (r : Copied h log t) :
    BatchInverse.Stored (Shifts.cell l v i) (byteView s.mem) (byteView t.mem)
      (BatchInverse.residue (byteView s.mem) (Shifts.slot (l.work + 8) h.fetch.index).base) := by
  rw [r.written,h.ready.2.1]
  exact Totals.copy_result _ _ _ (Shifts.location h.fetch.bank.room h.fetch.lt).1 rfl

theorem Visit.frame (h : Visit c l v p y u i s) (r : Copied h log t) :
    BatchInverse.Outside (Shifts.area l v) (byteView s.mem) (byteView t.mem) :=
  (h.written r).frame.widen (Shifts.location h.fetch.bank.room h.fetch.lt).2

theorem Visit.back (h : Visit c l v p y u i s) (r : Copied h log t)
    (ok : Values.Valid v cs es ps y)
    (target : canonical (c.base + 1231#64) = true) (rights : Grants c .back t) :
    Back c l v p y u i t := by
  obtain ⟨first,_,_,_,_,num⟩ := h.ready
  have keep := first.trans r.keep
  have b := h.fetch.bank
  have room := b.room
  have localMem := (Shifts.held room (h.frame r)).2
  have bank : Clear.Bank l v p u t := by
    apply b.move keep
    intro off small
    exact room.localWord localMem off (by omega)
  have progress := h.fetch.progress.step room ok h.fetch.lt (h.written r)
  have installed := r.path.keeps_code c.text h.atCopy.image
  refine ⟨r.pc,installed,bank,progress,keep.2.2.2.1.trans h.fetch.pointer,?_,keep.2.2.2.2.2.2.2.trans h.fetch.live,target,rights⟩
  rw [r.index,num,← h.fetch.idx]
  simp

#print axioms Visit.atCopy
#print axioms Visit.written
#print axioms Visit.frame
#print axioms Visit.back
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Shift
