import Proofs.BlsG1InSubgroup.RISCVInputAmbient
import Proofs.BlsG1InSubgroup.RISCVComparisonPlan
import Proofs.BlsG1Double.Representation

namespace Crypto.BlsG1InSubgroup.RISCV64

open Crypto.RISCV64 (Addr CPU BorrowAgreement)
open Crypto.AES128CTR.RISCV64 (runDecoded)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsG1Double (pointValue)
open EthLib.Cryptography.Bls (Fp G1)

set_option maxRecDepth 18000
set_option maxHeartbeats 3500000

attribute [local irreducible] runDecoded Probe.scanned

theorem point_values {s : CPU} {addr : Addr} {p : G1 Fp}
    (value : pointValue s.mem addr = Crypto.BlsG1Double.coordinates p) (j : Fin 3) :
    FieldValue s (addr + BitVec.ofNat 64 (48 * j.val)) (coordinates p.x p.y p.z j) := by
  fin_cases j
  · simpa [coordinates, FieldValue] using congrArg Prod.fst value
  · exact congrArg (fun a : Nat × Nat × Nat => a.2.1) value
  · exact congrArg (fun a : Nat × Nat × Nat => a.2.2) value

theorem input_ambient_facts {base : Addr} {s out : CPU}
    (valid : (fullStack s).Valid)
    (agreement : BorrowAgreement (scopeAt base s).protected (inputMarked s) out) :
    out.reg 2#5 = s.reg 2#5 - 448#64 ∧
    out.reg 9#5 = s.reg 10#5 ∧ out.reg 18#5 = s.reg 11#5 ∧
    SavedImage s out ∧
    (∀ a, (scopeAt base s).protected a → ¬(savedArea s).Contains a →
      out.mem.cells a = s.mem.cells a) := by
  have facts := input_marked_facts s
  have same (r : Crypto.RISCV64.Reg) : (inputMarked s).reg r = out.reg r := by
    unfold CPU.reg
    rw [agreement.registers]
  let captured := runDecoded (wrapperSpan 0 16) s
  have cap : CaptureEffect s captured := capture_effect s
  refine ⟨(same _).symm.trans facts.1, (same _).symm.trans facts.2.1,
    (same _).symm.trans facts.2.2.1, ?_, ?_⟩
  · apply facts.2.2.2.1.preserved valid
    intro a held
    apply Eq.symm
    apply agreement.memory
    apply Or.inr
    apply Or.inl
    rw [saved_slice] at held
    exact Crypto.BlsFp12Conjugate.slice_inside _ _ _ valid (by simp [fullStack]) (by decide) a held
  · intro a held outside
    calc
      out.mem.cells a = (inputMarked s).mem.cells a := (agreement.memory a held).symm
      _ = captured.mem.cells a := congrArg (·.cells a) facts.2.2.2.2
      _ = s.mem.cells a := capture_outside cap valid a outside

theorem input_ambient_infinity {s out : CPU} {p : G1 Fp}
    (valid : (fullStack s).Valid)
    (pointValid : (originalPoint s).Valid)
    (apart : (fullStack s).Disjoint (originalPoint s))
    (value : pointValue s.mem (s.reg 10#5) = Crypto.BlsG1Double.coordinates p)
    (mark : out.reg 19#5 = boolWord
      ((Probe.inputZ.scanned (runDecoded (wrapperSpan 0 16) s)).reg 5#5 == 0)) :
    out.reg 19#5 = boolWord p.isInfinity := by
  let captured := runDecoded (wrapperSpan 0 16) s
  have cap : CaptureEffect s captured := capture_effect s
  have addr : Probe.inputZ.address captured = s.reg 10#5 + 96#64 := by
    change captured.reg 9#5 + 96#64 = _
    rw [cap.point]
  have z : FieldValue s (s.reg 10#5 + 96#64) p.z := congrArg (fun a : Nat × Nat × Nat => a.2.2) value
  have capturedZ : FieldValue captured (s.reg 10#5 + 96#64) p.z := by
    apply z.preserved
    intro off fits
    apply capture_outside cap valid
    intro inside
    refine apart (s.reg 10#5 + 96#64 + BitVec.ofNat 64 off) ⟨?_, ?_⟩
    · rw [saved_slice] at inside
      exact Crypto.BlsFp12Conjugate.slice_inside _ _ _ valid (by simp [fullStack]) (by decide) _ inside
    · rw [BitVec.add_assoc, ← show BitVec.ofNat 64 96 = 96#64 from rfl, ← BitVec.ofNat_add]
      exact Crypto.ARM64.Imported.caller_region_contains_offset (originalPoint s) pointValid (96 + off)
        (by change 96 + off < 144; omega)
  have scan := (Probe.inputZ.scan_result captured).1
  change (Probe.inputZ.scanned captured).reg 5#5 = _ at scan
  have eq : (readWords captured.mem (s.reg 10#5 + 96#64)).value = Crypto.BlsFp6Mul.fromFp p.z :=
    capturedZ
  rw [mark]
  change boolWord ((Probe.inputZ.scanned captured).reg 5#5 == 0) = _
  rw [scan, addr, Crypto.BlsG1Add.zero_reduce, eq, Crypto.BlsG1InSubgroup.encoded_zero]
  rfl

theorem input_ambient_platform {base : Addr} {s out : CPU}
    (agreement : BorrowAgreement (scopeAt base s).protected (inputMarked s) out) :
    out.reg 3#5 = s.reg 3#5 ∧ out.reg 4#5 = s.reg 4#5 := by
  let capture := runDecoded (wrapperSpan 0 16) s
  let scanned := Probe.inputZ.scanned capture
  have checked : keeps (wrapperSpan 0 16) [3#5,4#5] = true := by decide +kernel
  have one (r : Crypto.RISCV64.Reg) (held : r ∈ ([3#5,4#5] : List Crypto.RISCV64.Reg))
      (keep : r ∈ wrapperRetained) (mark : r ≠ 19#5) : out.reg r = s.reg r := by
    have actual : out.reg r = (inputMarked s).reg r := by
      unfold CPU.reg
      rw [agreement.registers]
    exact actual.trans ((input_marker_retains scanned r keep mark).trans
      ((Probe.inputZ.retains capture r keep).trans (keeps_regs checked s r held)))
  exact ⟨one 3 (by decide) (by decide) (by decide),one 4 (by decide) (by decide) (by decide)⟩

#print axioms point_values
#print axioms input_ambient_facts
#print axioms input_ambient_infinity

end Crypto.BlsG1InSubgroup.RISCV64
