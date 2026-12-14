import Proofs.BlsFp2Sqrt.RISCVPowerGeometry

namespace Crypto.BlsFp2Sqrt.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU)
open Crypto.RISCV64.SailPort (ChunkCodePlacement RAMWindow)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFp6Mul.RISCV64 (view_mem restricted_scope restricted_exec restricted_read restricted_write)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpPow.RISCV64.Standard (Window)
open Crypto.Keccak256 (byteLength)

private abbrev powerScope (base : Addr) (s : CPU) := BlsFpPow.RISCV64.Standard.scope (powerAt base) s

private theorem power_exec {base : Addr} (s : CPU) {bytes : List (Array UInt8)} {addr : Addr}
    (place : ChunkCodePlacement bytes addr s.mem)
    (covered : ∀ p, (⟨addr, byteLength bytes + 2⟩ : Region).Contains p → (powerScope base s).protected p) :
    ChunkCodePlacement bytes addr (powerView base s).mem := by
  refine ⟨place.window, ?_, place.packed⟩
  rw [powerView, view_mem, restricted_exec]
  · exact place.executable
  · exact fun i fits => covered _ (caller_region_contains_offset ⟨addr, byteLength bytes + 2⟩ place.window.noWrap i fits)

private theorem can_read {base : Addr} {s : CPU} {p : Addr}
    (read : s.mem.canRead p 1 = true) (held : (powerScope base s).protected p) :
    (powerView base s).mem.canRead p 1 = true := by
  rw [powerView, view_mem, restricted_read]
  · exact read
  · intro i fit
    have zero : i = 0 := by omega
    simpa [zero] using held

private theorem can_write {base : Addr} {s : CPU} {p : Addr}
    (write : s.mem.canWrite p 1 = true) (held : (powerScope base s).exclusive p) :
    (powerView base s).mem.canWrite p 1 = true := by
  rw [powerView, view_mem, restricted_write]
  · exact write
  · intro i fit
    have zero : i = 0 := by omega
    simpa [zero] using held

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4500000 in
noncomputable def powerInvocation {base : Addr} {c : Invocation base} {s : CPU} {d : Fin 4}
    (atChild : PowerAt c s d) (ctx : Context c s) :
    BlsFpPow.RISCV64.Standard.Invocation (powerAt base) := by
  have stack := power_frame atChild
  have inp := atChild.source
  have out := atChild.result
  have expo := atChild.exponent
  have product := power_product base
  have aliasApart := distinct_slots c atChild.distinct
  have readable (p : Addr) (member : (frame c.cpu).Contains p) :=
    ctx.canRead p (c.readStack p member)
  have writable (p : Addr) (member : (frame c.cpu).Contains p) :=
    ctx.canWrite p (c.writeStack p member)
  have separate (p : Addr) (w : (powerScope base s).exclusive p) (h : (powerScope base s).shared p) : False := by
    have owns : (frame c.cpu).Contains p := w.elim (fun outPoint => slot_inside c d (out ▸ outPoint))
      (fun stackPoint => pow_frame_inside c p (stack ▸ stackPoint))
    rcases h with code | child | pool | one | literal | input
    · exact c.separated p (.inl owns) (.inl ⟨.power, code⟩)
    · have area : BlsFpPow.RISCV64.Standard.childArea (powerAt base) = codeArea base .multiply := by
        change (⟨BlsFpPow.RISCV64.Standard.calleeBase (powerAt base), _⟩ : Region) = _
        rw [product]; rfl
      exact c.separated p (.inl owns) (.inl ⟨.multiply, area ▸ child⟩)
    · exact c.separated p (.inl owns) (.inr (.inl (.inr (.inr (.inr (.inr (.inl pool)))))))
    · exact c.separated p (.inl owns) (.inr (.inl (.inr (.inr (.inr (.inl one))))))
    · exact c.separated p (.inl owns) (.inr (.inl (.inl (expo ▸ literal))))
    · rcases w with res | stackPart
      · exact input.2 res
      · exact pow_stack_separate c 1 p ⟨stack ▸ stackPart, inp ▸ input.1⟩
  refine {
    cpu := powerView base s
    pc := atChild.pc
    wrapper := ?_
    product := ?_
    wrapperPlacement := power_exec s (ctx.placement .power) (fun _ h => .inl (.inl h))
    childPlacement := ?_
    codeAligned := c.alignedCode .power
    childAligned := product.symm ▸ c.alignedCode .multiply
    linkAligned := atChild.linkAligned
    stackAligned := ?_
    stackAvailable := ?_
    stackRAM := ?_
    input := inp.symm ▸ slot_window c 1
    output := out.symm ▸ slot_window c d
    exponent := expo.symm ▸ c.exponent
    pool := c.pool
    one := c.one
    aliases := out.symm ▸ inp.symm ▸ aliasApart
    stackInput := stack.symm ▸ inp.symm ▸ pow_stack_separate c 1
    stackOutput := stack.symm ▸ out.symm ▸ pow_stack_separate c d
    stackExponent := fun p h => separate p (.inr h.1) (.inr (.inr (.inr (.inr (.inl h.2)))))
    stackPool := fun p h => separate p (.inr h.1) (.inr (.inr (.inl h.2)))
    stackOne := fun p h => separate p (.inr h.1) (.inr (.inr (.inr (.inl h.2))))
    outputExponent := fun p h => separate p (.inl h.1) (.inr (.inr (.inr (.inr (.inl h.2)))))
    outputPool := fun p h => separate p (.inl h.1) (.inr (.inr (.inl h.2)))
    outputOne := fun p h => separate p (.inl h.1) (.inr (.inr (.inr (.inl h.2))))
    separated := separate
    readableInput := ?_
    readableExponent := ?_
    readablePool := ?_
    readableOne := ?_
    readableStack := ?_
    writableStack := ?_
    writableOutput := ?_
    matchingPool := ?_
    matchingInverse := ?_
    matchingOne := ?_
    canonical := ?_
    permissions := restricted_scope (powerScope base s) s.mem }
  · intro i fits
    change UInt8.ofBitVec ((powerView base s).mem.read8 _) = _
    simp only [powerView, view_mem, BlsFp6Mul.RISCV64.restricted_read8]
    exact ctx.mapped.encoded .power i fits
  · rw [product]
    intro i fits
    change UInt8.ofBitVec ((powerView base s).mem.read8 _) = _
    simp only [powerView, view_mem, BlsFp6Mul.RISCV64.restricted_read8]
    exact ctx.mapped.encoded .multiply i fits
  · have intended := ctx.placement .multiply
    change ChunkCodePlacement BlsFpMul.Standard.riscvInstructions (nestedMulAt base) s.mem at intended
    rw [← product] at intended
    exact power_exec s intended (fun _ h => .inl (.inr (.inl h)))
  · change (s.reg 2#5).toNat % 16 = 0
    rw [atChild.work]
    exact work_aligned c
  · change 1008 ≤ (s.reg 2#5).toNat
    rw [atChild.work]
    have := stack_end c
    have := c.stackAvailable
    omega
  · change RAMWindow (BlsFpPow.RISCV64.Standard.fullStack s).base 1008
    rw [stack]
    exact c.stackRAM.offset (k := 112) (size := 1008) (by decide) (by decide)
  · intro p h
    exact can_read (readable p (slot_inside c 1 (inp ▸ h)))
      (.inl (.inr (.inr (.inr (.inr (.inr ⟨h, fun w => aliasApart p ⟨out ▸ w, inp ▸ h⟩⟩))))))
  · intro p h
    exact can_read (ctx.canRead p (c.readConstants p (.inl (expo ▸ h))))
      (.inl (.inr (.inr (.inr (.inr (.inl h))))))
  · intro p h
    exact can_read (ctx.canRead p (c.readConstants p (.inr (.inr (.inr (.inr (.inl h)))))))
      (.inl (.inr (.inr (.inl h))))
  · intro p h
    exact can_read (ctx.canRead p (c.readConstants p (.inr (.inr (.inr (.inl h))))))
      (.inl (.inr (.inr (.inr (.inl h)))))
  · exact fun p h => can_read (readable p (pow_frame_inside c p (stack ▸ h))) (.inr (.inr h))
  · exact fun p h => can_write (writable p (pow_frame_inside c p (stack ▸ h))) (.inr h)
  · exact fun p h => can_write (writable p (slot_inside c d (out ▸ h))) (.inl h)
  · simp only [powerView, view_mem, BlsFpInverse.RISCV64.Standard.keeps_values]; exact ctx.pool
  · simp only [powerView, view_mem, BlsFp6Mul.RISCV64.restricted_read64]; exact ctx.inverse
  · simp only [powerView, view_mem, BlsFpInverse.RISCV64.Standard.keeps_values]; exact ctx.one
  · change (readLimbs (powerView base s).mem (BlsFpPow.RISCV64.Standard.inputArea s).base).value < modulus
    rw [powerView, view_mem, BlsFpInverse.RISCV64.Standard.keeps_values, inp]; exact atChild.canonical

end Crypto.BlsFp2Sqrt.RISCV64
