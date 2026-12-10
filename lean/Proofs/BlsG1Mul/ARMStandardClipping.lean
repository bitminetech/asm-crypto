import Proofs.BlsG1Mul.ARMStandardContract

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000

namespace Crypto.BlsG1Mul.ARM64.Standard
open Arm64
open Crypto.Poly1305 (Word)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFp12Mul.ARM64 (view view_mem view_reg view_scoped restrict_byte_read restrict_byte_write code_view)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64)

theorem readWords_view (sc : BorrowScope) (m : Arm64.Memory) (p : Word) :
    BlsFpNeg.ARM64.readWords (restrictMem sc m) p = BlsFpNeg.ARM64.readWords m p := by
  simp only [BlsFpNeg.ARM64.readWords,restricted_read64]

theorem view_memory {base : Word} {s : State} (m : EntryMemory base s) :
    EntryMemory base (view (scopeAt base s) s) := by
  refine ⟨m.stackValid, ?_, ?_, m.pointValid, m.pointAway, ?_,
    m.scalarValid, m.scalarAway, ?_, m.outputValid, m.outputAway, m.outputPointAway,
    m.outputScalarAway, ?_, m.outputAligned, m.outputPool, m.outputOne, m.outputCode⟩
  · intro p hit
    exact restrict_byte_read (.inr (.inl hit)) (m.stackRead p hit)
  · intro p hit
    exact restrict_byte_write (.inl hit) (m.stackWrite p hit)
  · intro p hit
    exact restrict_byte_read (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hit))))))))) (m.pointRead p hit)
  · intro p hit
    exact restrict_byte_read (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr hit))))))))) (m.scalarRead p hit)
  · intro p hit
    exact restrict_byte_write (.inr hit) (m.outputWrite p hit)

theorem view_code_loaded {base : Word} {s : State} {image : Image}
    (loaded : (image.program base).CodeLoaded s.mem) :
    (image.program base).CodeLoaded (view (scopeAt base s) s).mem := by
  apply code_view loaded
  intro offset fits
  exact Or.inl (Or.inl ⟨image,offset,fits,rfl⟩)

theorem view_code {base : Word} {s : State} (c : EntryCode base s) :
    EntryCode base (view (scopeAt base s) s) := by
  refine ⟨?_,c.doubleValid,c.doubleAway,c.doublePoolValid,c.doublePoolAway,?_,?_,?_,
    ?_,c.addValid,c.addAway,c.addPoolValid,c.addPoolAway,?_,?_,?_,
    c.oneValid,c.oneAway,?_,?_⟩
  · intro image
    exact view_code_loaded (image := .double image) (c.doubleLoaded image)
  · intro op p hit
    exact restrict_byte_read (.inl (.inr (.inr (.inr (.inr (.inl ⟨op,hit⟩)))))) (c.doublePoolRead op p hit)
  · intro op
    simpa only [view_mem,readWords_view] using c.doubleModulus op
  · simpa only [view_mem,restricted_read64] using c.doubleInverse
  · intro image
    exact view_code_loaded (image := .add image) (c.addLoaded image)
  · intro op p hit
    exact restrict_byte_read (.inl (.inr (.inr (.inr (.inr (.inr (.inl ⟨op,hit⟩))))))) (c.addPoolRead op p hit)
  · intro op
    simpa only [view_mem,readWords_view] using c.addModulus op
  · simpa only [view_mem,restricted_read64] using c.addInverse
  · intro p hit
    exact restrict_byte_read (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl hit)))))))) (c.oneRead p hit)
  · simpa only [view_mem,readWords_view] using c.one

theorem view_point (sc : BorrowScope) (s : State) (p : Word) :
    BlsG1Double.readPoint (view sc s).mem p = BlsG1Double.readPoint s.mem p := by
  simp only [BlsG1Double.readPoint,view_mem,readWords_view]

theorem view_inputPoint (sc : BorrowScope) (s : State) :
    inputPoint (view sc s) = inputPoint s := by
  simp only [inputPoint, view_reg, view_point]

theorem view_scalar (sc : BorrowScope) (s : State) :
    scalarValue (view sc s) = scalarValue s := by
  simp only [scalarValue, view_reg, view_mem, Crypto.P256.ModAdd.ARM64.readLimbs, restricted_read64]

theorem view_same {a b : State} (sa sb : BorrowScope) (h : SamePublic a b) :
    SamePublic (view sa a) (view sb b) := by
  exact ⟨h.stack,h.output,h.point,h.scalar,h.link⟩

#print axioms view_point
#print axioms view_inputPoint
#print axioms view_scalar
#print axioms view_memory
#print axioms view_code
end Crypto.BlsG1Mul.ARM64.Standard
