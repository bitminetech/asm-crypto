import Proofs.Secp256k1Verify.RISCVLeafEffect
import Proofs.Secp256k1PointAdd.RISCVCaller
import Proofs.Secp256k1PointAdd.RISCVTrace

namespace Crypto.Secp256k1.Verify.RISCV64
open Sign (order same_limbs)
open Crypto.RISCV64 (CPU Access)
open Crypto.Poly1305.RISCV64 (loaded CodeGrants)
open Crypto.P256.PointLoad.ARM64 (Readable)
open Crypto.P256.PointLoad.RISCV64 (lift_grants)
open Crypto.P256.ModMul.RISCV64 (savedStack)
open Crypto.Ed25519.ScalarMul.RISCV64 (nativeGrants reorder_effect reorder_memory)
open PointAdd.RISCV64 (fieldImage fieldCode fieldRun field_public field_replay read64_granted write64_granted)
open Crypto.AES128CTR.RISCV64 (observations DataGrants)

set_option maxRecDepth 22000
set_option maxHeartbeats 3600000

def leafEvents (j : Fin 8) (s : CPU) := observations (fieldCode (fieldKind j)) s

variable {sp pool base j b v} {s t : CPU}

theorem AtScalar.leaf_grants (pos : AtScalar base sp pool j s)
    (h : LeafData s.mem sp pool 992 j b v) (w : NativeWindow s.mem sp 992)
    (rd : Readable s.mem (orderRecord pool)) : DataGrants (fieldCode (fieldKind j)) s := by
  have read (c : Cell) := read64_granted _ _ (w.permit (scalar_cell w.toSpace c)).1
    (w.toSpace.slot_align _ _ c.layout.2.2)
  have lhs off (al : off % 8 = 0) (fit : off+8 ≤ 32) :
      (Access.read (s.reg 10 + BitVec.ofNat 64 off) .double).permitted s.mem = true := by
    rw [pos.lhs]
    exact read _ off al fit
  have rhs off (al : off % 8 = 0) (fit : off+8 ≤ 32) :
      (Access.read (s.reg 11 + BitVec.ofNat 64 off) .double).permitted s.mem = true := by
    rw [pos.field_right h.right]
    exact read _ off al fit
  have write off (al : off % 8 = 0) (fit : off+8 ≤ 32) :
      (Access.write (s.reg 13 + BitVec.ofNat 64 off) .double).permitted s.mem = true := by
    rw [pos.output]
    exact write64_granted _ _ (w.permit (scalar_cell w.toSpace (scalarAt j).dst)).2
      (w.toSpace.slot_align _ _ (scalarAt j).dst.layout.2.2) _ al fit
  have table off (al : off % 8 = 0) (fit : off+8 ≤ 40) :
      (Access.read (s.reg 12 + BitVec.ofNat 64 off) .double).permitted s.mem = true := by
    rw [pos.modulus]
    exact read64_granted _ _ rd h.shape.aligned off al (by change off+8 ≤ 104; omega)
  have fit := w.toSpace.stack 0 32 (by decide)
  have save := w.permit fit
  have al := w.toSpace.aligned_stack 0 32 (by decide) (by decide)
  have addr : savedStack s = (substack sp 0 32).base := by
    rw [savedStack,pos.stack,Space.stack_zero]
    rfl
  have saveRead off (aln : off % 8 = 0) (size : off+8 ≤ 32) :
      (Access.read (savedStack s + BitVec.ofNat 64 off) .double).permitted s.mem = true := by
    rw [addr]
    exact read64_granted _ _ save.1 al off aln size
  have saveWrite off (aln : off % 8 = 0) (size : off+8 ≤ 32) :
      (Access.write (savedStack s + BitVec.ofNat 64 off) .double).permitted s.mem = true := by
    rw [addr]
    exact write64_granted _ _ save.2 al off aln size
  rcases field_kind j with add|mul
  · rw [add]
    exact Crypto.Ed25519.ScalarAdd.RISCV64.call_grants ⟨lhs,rhs,fun off a f => table off a (by omega),write⟩
  · rw [mul]
    apply lift_grants
    apply nativeGrants
    constructor <;> simp only [savedStack,reorder_memory,reorder_effect] <;>
      first | exact lhs | exact rhs | exact table | exact write | exact saveRead | exact saveWrite

theorem AtScalar.leaf_replay (pos : AtScalar base sp pool j s)
    (image : loaded (fieldImage (fieldKind j)) (base + destination (operation (scalarSite j))) s)
    (exec : CodeGrants (fieldImage (fieldKind j)) (base + destination (operation (scalarSite j))) s)
    (data : DataGrants (fieldCode (fieldKind j)) s) :
    Crypto.P256.ModAdd.RISCV64.Linked.Replay (fieldImage (fieldKind j))
      (base + destination (operation (scalarSite j))) s (leafEvents j s) (fieldRun (fieldKind j) s) :=
  field_replay pos.pc image exec data

theorem AtScalar.leaf_public (p : AtScalar base sp pool j s) (q : AtScalar base sp pool j t) :
    leafEvents j s = leafEvents j t :=
  field_public _ ⟨p.pc.trans q.pc.symm,p.lhs.trans q.lhs.symm,p.rhs.trans q.rhs.symm,
    p.modulus.trans q.modulus.symm,p.output.trans q.output.symm,p.link.trans q.link.symm,p.stack.trans q.stack.symm⟩

end Crypto.Secp256k1.Verify.RISCV64
