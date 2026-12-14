import Proofs.BlsFp2Sqrt.RISCVScalarGrants
import Proofs.BlsFpMul.RISCVTrace

namespace Crypto.BlsFp2Sqrt.RISCV64

open Crypto.BlsFp2Inverse.RISCV64 (mulCode multiply_kept)

open Crypto.RISCV64 (Addr CPU Reg)
open Crypto.AES128CTR.RISCV64 (Op observations observations_append runDecoded)
open Crypto.P256.ModAdd.RISCV64 (sized_phase_public sizedPhaseChecked)

theorem prepare_public (i : Site) {base : Addr} {s t : CPU}
    (pcS : s.pc = base + BitVec.ofNat 64 (site i).start)
    (pcT : t.pc = base + BitVec.ofNat 64 (site i).start) :
    observations ((site i).prepare ++ [(site i).call]) s =
      observations ((site i).prepare ++ [(site i).call]) t := by
  have first := sized_phase_public
    (show sizedPhaseChecked 48 [] [] (site i).prepare = true by fin_cases i <;> decide +kernel)
    (by fin_cases i <;> decide +kernel) (pcS.trans pcT.symm)
    (by intro r h; change r ∈ ([] : List Reg) at h; simp at h)
  have next : (arguments i s).pc = (arguments i t).pc :=
    (prepare_effect i s base pcS).pc.trans (prepare_effect i t base pcT).pc.symm
  have last := sized_phase_public
    (show sizedPhaseChecked 48 [] [] [(site i).call] = true by fin_cases i <;> decide +kernel)
    (by fin_cases i <;> decide +kernel) next
    (by intro r h; change r ∈ ([] : List Reg) at h; simp at h)
  rw [observations_append, observations_append, first]
  exact congrArg (observations (site i).prepare t ++ ·) last

theorem operand_public {base : Addr} {c d : Invocation base} (same : SamePublic c d) (p : Pointer) :
    operandArea base c.cpu p = operandArea base d.cpu p := by
  cases p with
  | work j => simp only [operandArea, slot, frame, same.stack]
  | input j =>
    have input : c.cpu.reg 10 = d.cpu.reg 10 := same.input
    simp only [operandArea, coefficient, inputArea, input]
  | sqrtExponent => rfl

theorem scalar_public {base : Addr} {c d : Invocation base} (same : SamePublic c d)
    {i : Site} (kind : scalarSites i) {s t a b : CPU}
    (left : Entered c i s a) (right : Entered d i t b) :
    BlsFpAdd.RISCV64.Standard.EntryPublic a b := by
  have pa := scalar_at left kind
  have pb := scalar_at right kind
  have dst := operand_public same (.work (destination i))
  have rhs : rightArea base c.cpu i = rightArea base d.cpu i := by
    unfold rightArea
    split
    · rfl
    · exact operand_public same _
  refine ⟨left.target.trans right.target.symm, ?_, ?_, ?_, left.link.trans right.link.symm, ?_⟩
  · exact pa.lhs.trans ((congrArg Crypto.Baseline.Region.base (operand_public same _)).trans pb.lhs.symm)
  · exact pa.rhs.trans ((congrArg Crypto.Baseline.Region.base rhs).trans pb.rhs.symm)
  · exact pa.dst.trans ((congrArg Crypto.Baseline.Region.base dst).trans pb.dst.symm)
  · rw [left.pointers.work, right.pointers.work, work_address, work_address, same.stack]

private theorem observations_core (ops : List Crypto.Poly1305.RISCV64.Op) (s : CPU) :
    observations (ops.map .core) s = Crypto.Poly1305.RISCV64.observations ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih => exact congrArg (_ :: ·) (ih (op.step s))

theorem multiplication_public {s t : CPU} (same : BlsFpAdd.RISCV64.Standard.EntryPublic s t) :
    observations mulCode s = observations mulCode t := by
  rw [mulCode, observations_core, observations_core]
  apply Crypto.BlsFpMul.RISCV64.StandardCall.public_trace
  refine ⟨same.pc, ?_⟩
  intro r held
  simp only [Crypto.BlsFpMul.RISCV64.StandardCall.initialRegisters, List.mem_cons, List.not_mem_nil, or_false] at held
  rcases held with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [Crypto.RISCV64.reg_zero, Crypto.RISCV64.reg_zero]
  · exact same.link
  · exact same.stack
  · exact same.left
  · exact same.right
  · exact same.output

end Crypto.BlsFp2Sqrt.RISCV64
