import Proofs.BlsFp2Sqrt.RISCVContext
import Proofs.BlsFpInverse.RISCVStandardPaired
import Proofs.BlsFp2Inverse.RISCVInverseCall

namespace Crypto.BlsFp2Sqrt.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFp2Inverse.RISCV64 (even_offset)
open Crypto.HMACSHA256 (regionSlice)
open Crypto.BlsFpNeg (modulus)

abbrev InverseAt {base : Addr} (c : Invocation base) (s t : CPU) := Entered c 10 s t

theorem inverse_product (base : Addr) : BlsFpInverse.RISCV64.Standard.productAt (inverseAt base) = nestedMulAt base := by
  unfold BlsFpInverse.RISCV64.Standard.productAt
  rw [inverse_power, power_product]

theorem inverse_regions {base : Addr} {c : Invocation base} {s t : CPU} (entry : InverseAt c s t) :
    BlsFpInverse.RISCV64.Standard.inputArea t = slot c.cpu 1 ∧ BlsFpInverse.RISCV64.Standard.outputArea t = slot c.cpu 0 ∧
      BlsFpInverse.RISCV64.Standard.frame t = childFrame c.cpu := by
  constructor
  · unfold BlsFpInverse.RISCV64.Standard.inputArea
    rw [entry.arg0]
    rfl
  constructor
  · unfold BlsFpInverse.RISCV64.Standard.outputArea
    rw [entry.arg1 rfl]
    rfl
  unfold BlsFpInverse.RISCV64.Standard.frame
  change (⟨t.reg 2#5 - 1120#64, 1120⟩ : Region) = childFrame c.cpu
  rw [entry.pointers.work, work_address]
  change (⟨c.cpu.reg 2 - 304#64 - 1120#64, 1120⟩ : Region) =
    ⟨c.cpu.reg 2 - 1424#64 + 0#64, 1120⟩
  rw [BitVec.sub_sub, BitVec.add_zero]
  rfl

private theorem inverse_writes {base : Addr} {c : Invocation base} {s t : CPU} (entry : InverseAt c s t)
    (p : Addr) (owns : (BlsFpInverse.RISCV64.Standard.scope (inverseAt base) t).exclusive p) :
    (frame c.cpu).Contains p := by
  obtain ⟨src, dst, child⟩ := inverse_regions entry
  rcases owns with out | stack
  · exact slot_inside c 0 (dst ▸ out)
  · exact child_inside c p (child ▸ stack)

private theorem inverse_shared {base : Addr} {c : Invocation base} {s t : CPU} (entry : InverseAt c s t)
    (p : Addr) (held : (BlsFpInverse.RISCV64.Standard.scope (inverseAt base) t).shared p) :
    (scope base c.cpu).shared p ∨ (slot c.cpu 1).Contains p := by
  rcases held with a|b|d|pool|one|expo|input
  · exact .inl (.inl ⟨.inverse, a⟩)
  · left
    have sameArea : BlsFpInverse.RISCV64.Standard.powerArea (inverseAt base) = codeArea base .power := by
      unfold BlsFpInverse.RISCV64.Standard.powerArea
      rw [inverse_power]
      rfl
    exact .inl ⟨.power, sameArea ▸ b⟩
  · left
    have sameArea : BlsFpInverse.RISCV64.Standard.productArea (inverseAt base) = codeArea base .multiply := by
      change (⟨BlsFpInverse.RISCV64.Standard.productAt (inverseAt base), _⟩ : Region) = _
      rw [inverse_product]
      rfl
    exact .inl ⟨.multiply, sameArea ▸ d⟩
  · left
    have sameArea : BlsFpInverse.RISCV64.Standard.poolArea (inverseAt base) = poolArea base := by
      unfold BlsFpInverse.RISCV64.Standard.poolArea poolArea; rw [inverse_power]
    exact .inr (.inl (.inr (.inr (.inr (.inr (.inl (sameArea ▸ pool)))))))
  · left
    have sameArea : BlsFpInverse.RISCV64.Standard.oneArea (inverseAt base) = oneArea base := by
      unfold BlsFpInverse.RISCV64.Standard.oneArea oneArea; rw [inverse_power]
    exact .inr (.inl (.inr (.inr (.inr (.inl (sameArea ▸ one))))))
  · exact .inl (.inr (.inl (.inr (.inr (.inl expo)))))
  · exact .inr ((inverse_regions entry).1 ▸ input)

theorem inverse_held {base : Addr} {c : Invocation base} {s t : CPU} (entry : InverseAt c s t) (p : Addr)
    (held : (BlsFpInverse.RISCV64.Standard.scope (inverseAt base) t).protected p) :
    (scope base c.cpu).protected p := by
  rcases held with shared | own
  · exact (inverse_shared entry p shared).elim Or.inl (fun slot => .inr (.inl (slot_inside c 1 slot)))
  · exact .inr (.inl (inverse_writes entry p own))

theorem inverse_separation {base : Addr} {c : Invocation base} {s t : CPU} (entry : InverseAt c s t) (p : Addr)
    (owns : (BlsFpInverse.RISCV64.Standard.scope (inverseAt base) t).exclusive p)
    (seen : (BlsFpInverse.RISCV64.Standard.scope (inverseAt base) t).shared p) : False := by
  rcases inverse_shared entry p seen with shared | input
  · exact c.separated p (.inl (inverse_writes entry p owns)) shared
  · rcases owns with out | stack
    · exact distinct_slots c (by decide : (0 : Fin 4) ≠ 1) p ⟨(inverse_regions entry).2.1 ▸ out, input⟩
    · exact child_disjoint_slot c 1 p ⟨(inverse_regions entry).2.2 ▸ stack, input⟩

set_option maxRecDepth 19000 in
noncomputable def inverseInvocation {base : Addr} {c : Invocation base} {s t : CPU}
    (entry : InverseAt c s t) (ctx : Context c t)
    (canonical : (readLimbs t.mem (slot c.cpu 1).base).value < modulus) :
    BlsFpInverse.RISCV64.Standard.Invocation (inverseAt base) := by
  have src := (inverse_regions entry).1
  have dest := (inverse_regions entry).2.1
  have child := (inverse_regions entry).2.2
  have oneEq : BlsFpInverse.RISCV64.Standard.oneArea (inverseAt base) = oneArea base := by
    unfold BlsFpInverse.RISCV64.Standard.oneArea oneArea; rw [inverse_power]
  have poolEq : BlsFpInverse.RISCV64.Standard.poolArea (inverseAt base) = poolArea base := by
    unfold BlsFpInverse.RISCV64.Standard.poolArea poolArea; rw [inverse_power]
  refine {
    cpu := t
    pc := entry.target
    codeAligned := c.alignedCode .inverse
    inverseCode := ctx.mapped.encoded .inverse
    inversePlacement := ctx.placement .inverse
    powerCode := ?_
    powerPlacement := ?_
    productCode := ?_
    productPlacement := ?_
    returnAligned := ?_
    stackAligned := ?_
    stackAvailable := ?_
    stackRAM := ?_
    input := src.symm ▸ slot_window c 1
    output := dest.symm ▸ slot_window c 0
    literal := c.inverseLiteral
    pool := poolEq.symm ▸ c.pool
    one := oneEq.symm ▸ c.one
    disjoint := dest.symm ▸ src.symm ▸ distinct_slots c (by decide : (0 : Fin 4) ≠ 1)
    stackInput := child.symm ▸ src.symm ▸ child_disjoint_slot c 1
    stackOutput := child.symm ▸ dest.symm ▸ child_disjoint_slot c 0
    separated := inverse_separation entry
    inputRead := fun p held => ctx.canRead p (c.readStack p (slot_inside c 1 (src ▸ held)))
    stackRead := fun p held => ctx.canRead p (c.readStack p (child_inside c p (child ▸ held)))
    stackWrite := fun p held => ctx.canWrite p (c.writeStack p (child_inside c p (child ▸ held)))
    outputWrite := fun p held => ctx.canWrite p (c.writeStack p (slot_inside c 0 (dest ▸ held)))
    exponentRead := fun p held => ctx.canRead p (c.readConstants p (.inr (.inr (.inl held))))
    oneRead := fun p held => ctx.canRead p (c.readConstants p (.inr (.inr (.inr (.inl (oneEq ▸ held))))))
    poolRead := fun p held => ctx.canRead p (c.readConstants p (.inr (.inr (.inr (.inr (.inl (poolEq ▸ held)))))))
    exponentMatch := ctx.inverse_exponent
    oneMatch := ?_
    poolMatch := ?_
    inverseMatch := ?_
    inputReduced := ?_ }
  · rw [inverse_power]; exact ctx.mapped.encoded .power
  · rw [inverse_power]; exact ctx.placement .power
  · rw [inverse_product]; exact ctx.mapped.encoded .multiply
  · rw [inverse_product]; exact ctx.placement .multiply
  · rw [entry.link]; exact even_offset _ _ (c.alignedCode .wrapper) (by decide)
  · rw [entry.pointers.work]; exact work_aligned c
  · rw [entry.pointers.work]
    have := stack_end c
    have := c.stackAvailable
    omega
  · rw [child]; exact child_ram c
  · rw [oneEq]; exact ctx.one
  · rw [poolEq]; exact ctx.pool
  · rw [poolEq]; exact ctx.inverse
  · rw [BlsFpInverse.RISCV64.Standard.inputValue, src]; exact canonical

theorem inverse_cpu {base : Addr} {c : Invocation base} {s t : CPU}
    (entry : InverseAt c s t) (ctx : Context c t)
    (canonical : (readLimbs t.mem (slot c.cpu 1).base).value < modulus) :
    (inverseInvocation entry ctx canonical).cpu = t := rfl

end Crypto.BlsFp2Sqrt.RISCV64
