import Proofs.BlsG1Uncompress.RISCVSailReplay
import Proofs.BlsG1Uncompress.RISCVFiniteLinkedSuccess
import Proofs.BlsFpAdd.RISCVStandardEntryPath
import Proofs.BlsFpNeg.RISCV64StandardSailImage

set_option maxRecDepth 20000
namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.Baseline (BorrowScope)
open Crypto.RISCV64 (CPU Addr)
open Crypto.Keccak256 (byteLength)
open Crypto.RISCV64.SailPort (RAMWindow)

abbrev canonicalTarget (base : Addr) : Addr :=
  Crypto.BlsFpSignBit.RISCV64.StandardCall.canonicalBase (signStandardTarget base)

def linkedPolyChildren (base : Addr) : List (List (Array UInt8) × Addr) :=
  [(Crypto.BlsFpFromBytes.Standard.riscvInstructions, parserTarget base),
    (Crypto.BlsFpMul.Standard.riscvInstructions, squareStandardTarget base),
    (Crypto.BlsFpSignBit.Standard.riscvInstructions, signStandardTarget base),
    (Crypto.BlsFpCanonical.Standard.riscvInstructions, canonicalTarget base)]

def linkedScalarChildren (base : Addr) : List (List (Array UInt8) × Addr) :=
  [(Crypto.BlsFpAdd.StandardImage.riscvInstructions, addStandardTarget base),
    (Crypto.BlsFpNeg.StandardImage.riscvInstructions, negStandardTarget base)]

theorem parser_multiply_target (base : Addr) :
    Crypto.BlsFpFromBytes.StandardRISCV64.multiplyBase (parserTarget base) = squareStandardTarget base := by
  simp only [Crypto.BlsFpFromBytes.StandardRISCV64.multiplyBase, parserTarget, squareStandardTarget,
    Crypto.BlsFpFromBytes.Standard.riscvMulDelta, riscvFromBytesDelta, riscvMulDelta]
  bv_omega

theorem canonical_multiply_target (base : Addr) :
    Crypto.BlsFpCanonical.RISCV64.StandardCall.multiplyBase (canonicalTarget base) = squareStandardTarget base := by
  simp only [canonicalTarget, Crypto.BlsFpCanonical.RISCV64.StandardCall.multiplyBase,
    Crypto.BlsFpSignBit.RISCV64.StandardCall.canonicalBase, signStandardTarget, squareStandardTarget,
    Crypto.BlsFpSignBit.Standard.riscvCanonicalDelta, Crypto.BlsFpCanonical.Standard.riscvMulDelta,
    riscvSignBitDelta, riscvMulDelta]
  bv_omega

theorem cube_multiply_target (base : Addr) : cubeStandardTarget base = squareStandardTarget base := rfl

theorem parser_linked (base : Addr) :
    (Crypto.BlsFpFromBytes.Standard.riscvInstructions, parserTarget base) ∈ linkedPolyChildren base :=
  List.mem_cons_self

theorem multiply_linked (base : Addr) :
    (Crypto.BlsFpMul.Standard.riscvInstructions, squareStandardTarget base) ∈ linkedPolyChildren base :=
  List.mem_cons_of_mem _ List.mem_cons_self

theorem sign_linked (base : Addr) :
    (Crypto.BlsFpSignBit.Standard.riscvInstructions, signStandardTarget base) ∈ linkedPolyChildren base :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

theorem canonical_linked (base : Addr) :
    (Crypto.BlsFpCanonical.Standard.riscvInstructions, canonicalTarget base) ∈ linkedPolyChildren base :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))

theorem add_linked (base : Addr) :
    (Crypto.BlsFpAdd.StandardImage.riscvInstructions, addStandardTarget base) ∈ linkedScalarChildren base :=
  List.mem_cons_self

theorem neg_linked (base : Addr) :
    (Crypto.BlsFpNeg.StandardImage.riscvInstructions, negStandardTarget base) ∈ linkedScalarChildren base :=
  List.mem_cons_of_mem _ List.mem_cons_self

private theorem sign_certificate : PolyCertificate Crypto.BlsFpSignBit.Standard.riscvInstructions :=
  ⟨Crypto.BlsFpSignBit.RISCV64.StandardCall.Image.wrapper.valid,
    Crypto.BlsFpSignBit.RISCV64.StandardCall.Image.wrapper.certificate⟩

theorem linked_placement {base : Addr} {scope : BorrowScope}
    (sqrt : Crypto.BlsFpSqrt.RISCV64.Standard.Placement (sqrtStandardTarget base) scope)
    (ram : ∀ p, scope.protected p → RAMWindow p 1) :
    SailPlacement scope base (linkedPolyChildren base) (linkedScalarChildren base) := by
  refine ⟨?_, ?_, sqrt, ram⟩
  · intro bytes addr member
    simp only [linkedPolyChildren, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with hit | hit | hit | hit
    · rw [(Prod.mk.inj hit).1]
      exact ⟨Crypto.BlsFpFromBytes.StandardRISCV64.wrapper_valid, Crypto.BlsFpFromBytes.StandardRISCV64.sail_certificate⟩
    · rw [(Prod.mk.inj hit).1]
      exact ⟨Crypto.BlsFpMul.RISCV64.StandardCall.operand_forms, Crypto.BlsFpMul.RISCV64.StandardCall.sail_certificate⟩
    · rw [(Prod.mk.inj hit).1]
      exact sign_certificate
    · rw [(Prod.mk.inj hit).1]
      exact ⟨Crypto.BlsFpCanonical.RISCV64.StandardCall.wrapper_valid,
        Crypto.BlsFpCanonical.RISCV64.StandardCall.wrapper_certificate⟩
  · intro bytes addr member
    simp only [linkedScalarChildren, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with hit | hit
    · rw [(Prod.mk.inj hit).1]
      exact Crypto.BlsFpAdd.RISCV64.Standard.sail_image
    · rw [(Prod.mk.inj hit).1]
      exact Crypto.BlsFpNeg.RISCV64.Standard.Actual.sail_image

end Crypto.BlsG1Uncompress.RISCV64
