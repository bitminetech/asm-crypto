import Proofs.BlsG2Uncompress.RISCVRootReject
import Proofs.BlsFp2SignBit.RISCVStandardEqual
import Proofs.BlsG2Uncompress.ARMSignGeometry

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsG2Uncompress.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants)
open Crypto.BlsFpNeg (FieldElement)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp2Add (Element)
open Crypto.BlsG2Uncompress.ARM64 (readMemoryBytes)

variable {base : Addr} {s t a b u v : CPU} {high : Bool} {events : List (List Access)}


open Crypto.BlsFp2SignBit.RISCV64.StandardCall
open Crypto.Baseline (BorrowScope)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem view_register restricted_scope restricted_read64 restricted_read8
  restricted_exec restricted_read restricted_write)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.ARM64.Imported (caller_region_contains_offset)

private theorem restrict_byte_read {sc : BorrowScope} {m : Arm64.Memory} {p : Addr}
    (held : sc.protected p) (granted : m.canRead p 1 = true) :
    (Crypto.BlsFp6Mul.RISCV64.restrictMem sc m).canRead p 1 = true := by
  have one : ∀ i < 1, sc.protected (p + BitVec.ofNat 64 i) := by
    intro i hi
    have eq : i = 0 := by omega
    subst i
    simpa using held
  exact (restricted_read one).trans granted

private theorem restrict_byte_write {sc : BorrowScope} {m : Arm64.Memory} {p : Addr}
    (held : sc.exclusive p) (granted : m.canWrite p 1 = true) :
    (Crypto.BlsFp6Mul.RISCV64.restrictMem sc m).canWrite p 1 = true := by
  have one : ∀ i < 1, sc.exclusive (p + BitVec.ofNat 64 i) := by
    intro i hi
    have eq : i = 0 := by omega
    subst i
    simpa using held
  exact (restricted_write one).trans granted

noncomputable def signView {base : Addr} (c : AmbientInvocation base) : Invocation base := by
  let sc := scope base c.cpu
  refine {
    cpu := view sc c.cpu
    pc := c.pc
    images := ?_
    imageValid := c.imageValid
    executable := ?_
    imageAlign := c.imageAlign
    stackAlign := c.stackAlign
    returnAlign := c.returnAlign
    outputAlign := c.outputAlign
    inputAlign := c.inputAlign
    constantsAlign := c.constantsAlign
    childConstantsAlign := c.childConstantsAlign
    stackRoom := c.stackRoom
    stackValid := c.stackValid
    inputValid := c.inputValid
    outputValid := c.outputValid
    constantsValid := c.constantsValid
    childConstantsValid := c.childConstantsValid
    stackOutput := c.stackOutput
    scopeSeparated := c.scopeSeparated
    readInput := ?_
    readConstants := ?_
    readChildConstants := ?_
    readStack := ?_
    writeStack := ?_
    writeOutput := ?_
    lowCanonical := ?_
    highCanonical := ?_
    constants := ?_
    inverse := ?_
    childConstants := ?_
    childInverse := ?_
    permissions := restricted_scope sc c.cpu.mem }
  · intro r i hi
    change UInt8.ofBitVec ((view sc c.cpu).mem.read8 (r.address base + BitVec.ofNat 64 i)) = _
    rw [view_mem, restricted_read8]
    exact c.images r i hi
  · intro r
    rw [view_mem, restricted_exec (scope := sc) (m := c.cpu.mem) (by
      intro i valid
      exact .inl (.inl ⟨r, caller_region_contains_offset _ (c.imageValid r) _ valid⟩))]
    exact c.executable r
  · intro p h
    exact restrict_byte_read (.inl (.inr (.inr (.inl h)))) (c.readInput p h)
  · intro p h
    exact restrict_byte_read (.inl (.inr (.inl h))) (c.readConstants p h)
  · intro p h
    exact restrict_byte_read (.inl (.inr (.inr (.inr h)))) (c.readChildConstants p h)
  · intro p h
    exact restrict_byte_read (.inr (.inr h)) (c.readStack p h)
  · intro p h
    exact restrict_byte_write (.inr h) (c.writeStack p h)
  · intro p h
    exact restrict_byte_write (.inl h) (c.writeOutput p h)
  · simpa [coefficient, readLimbs, restricted_read64] using c.lowCanonical
  · simpa [coefficient, readLimbs, restricted_read64] using c.highCanonical
  · simpa [readLimbs, restricted_read64] using c.constants
  · simpa [restricted_read64] using c.inverse
  · simpa [readLimbs, restricted_read64] using c.childConstants
  · simpa [restricted_read64] using c.childInverse

theorem sign_view_cpu {base : Addr} (c : AmbientInvocation base) :
    (signView c).cpu = view (scope base c.cpu) c.cpu := rfl

theorem sign_restore {base : Addr} {sc : BorrowScope} {s t : CPU} {events : List (List Access)}
    (run : LinkedRun base s events t) (actual : CPU) (same : s = view sc actual) :
    ∃ out, LinkedRun base actual events out ∧ t = view sc out ∧
      ∀ p, ¬sc.exclusive p → out.mem.cells p = actual.mem.cells p := by
  induction run generalizing actual with
  | done => exact ⟨actual, .done _, same, fun _ _ => rfl⟩
  | segment proof _ ih =>
    obtain ⟨mid, first, agreement, quiet⟩ := Crypto.Kzg.Challenge.RISCV64.restore_replay proof actual same
    obtain ⟨out, rest, compared, outside⟩ := ih mid agreement
    exact ⟨out, .segment first rest, compared, fun p away => (outside p away).trans (quiet p away)⟩


theorem sign_stable (path : LinkedRun base s events t) : Stable s t := by
  induction path with
  | done => exact .refl _
  | segment first _ ih => exact (poly_stable first).trans ih

#print axioms sign_view_cpu
#print axioms sign_restore
#print axioms sign_stable

end Crypto.BlsG2Uncompress.RISCV64
