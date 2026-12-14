import Proofs.BlsFp6Inverse.RISCVDispatch
import Proofs.BlsFp2Inverse.RISCVSerial

namespace Crypto.BlsFp6Inverse.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort (RAMWindow)
open Crypto.BlsFp6Mul (reduced)
open Crypto.BlsFpPow.RISCV64.Standard (ReadSame)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.HMACSHA256 (frame_base_end)

private abbrev QuadraticInvocation := Crypto.BlsFp2Inverse.RISCV64.Invocation

def inverseSite : Site := ⟨4, .inverse (.work 3)⟩

private theorem frame_equals {origin s : CPU} (h : Pointers origin s) :
    Crypto.BlsFp2Inverse.RISCV64.frame s = (layout origin).child := by
  rw [child_stack]
  change (⟨s.reg 2#5 - 1248#64, 1248⟩ : Region) = _
  rw [h.work]

private theorem even_link (base : Addr) (offset : Nat) (baseEven : base.toNat % 2 = 0)
    (offsetEven : offset % 2 = 0) : (base + BitVec.ofNat 64 (offset + 4)).toNat % 2 = 0 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64),
    Nat.add_mod, baseEven, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64)]
  omega

set_option maxHeartbeats 4000000 in
def inverse_invocation {base : Addr} (c : Invocation base) {s : CPU} {off : Nat}
    (entry : Entered c.cpu s inverseSite off) (ctx : Context c s) (even : off % 2 = 0)
    (canonical : reduced (read (layout c.cpu) s.mem (.work 3))) : QuadraticInvocation (inverseBase c.cpu) := by
  let l := layout c.cpu
  let source := Operand.work 3
  let target := Operand.work 4
  have x0 := entry.argument0 source rfl
  have x1 := entry.argument1 target rfl
  have inputEq : Crypto.BlsFp2Inverse.inputArea (Crypto.BlsFp2Inverse.RISCV64.layout s) = source.region l := by
    change (⟨s.reg 10#5, 96⟩ : Region) = _
    rw [x0]
    rfl
  have outputEq : Crypto.BlsFp2Inverse.outputArea (Crypto.BlsFp2Inverse.RISCV64.layout s) = target.region l := by
    change (⟨s.reg 11#5, 96⟩ : Region) = _
    rw [x1]
    rfl
  have stack := frame_equals entry.pointers
  have valid := valid_layout c
  have inputInside (p : Addr) (hit : (source.region l).Contains p) : (frame c.cpu).Contains p :=
    work_inside c p (Operand.inside valid source hit)
  have outputInside (p : Addr) (hit : (target.region l).Contains p) : (frame c.cpu).Contains p :=
    work_inside c p (Operand.inside valid target hit)
  have exclusive (p : Addr) (held : (Crypto.BlsFp2Inverse.RISCV64.scope (inverseBase c.cpu) s).exclusive p) :
      (scope c.cpu).exclusive p := by
    rcases held with out | frame
    · rw [outputEq] at out
      exact .inr (outputInside p out)
    · exact .inr (child_inside c p (stack ▸ frame))
  have parentCode (p : Addr) (i : Crypto.BlsFp2Inverse.RISCV64.Image)
      (held : (Crypto.BlsFp2Inverse.RISCV64.codeArea (inverseBase c.cpu) i).Contains p) :
      (scope c.cpu).shared p := .inl ⟨.inverse i, held⟩
  have spEnd := frame_base_end (c.cpu.reg 2) 592 (by have := c.stackAvailable; change 1840 ≤ _ at this; omega)
  have nestedRAM : RAMWindow (layout c.cpu).child.base 1248 := c.stackRAM.prefix (by decide)
  have exp : ReadSame s.mem c.cpu.mem (Crypto.BlsFp2Inverse.RISCV64.exponentArea (inverseBase c.cpu)) :=
    fun p h => ctx.constant p (.inl (.inl h))
  have pool : ReadSame s.mem c.cpu.mem (Crypto.BlsFp2Inverse.RISCV64.poolArea (inverseBase c.cpu)) :=
    fun p h => ctx.constant p (.inl (.inr (.inr (.inl h))))
  have add : ReadSame s.mem c.cpu.mem (Crypto.BlsFp2Inverse.RISCV64.addArea (inverseBase c.cpu)) :=
    fun p h => ctx.constant p (.inl (.inr (.inr (.inr (.inl h)))))
  have neg : ReadSame s.mem c.cpu.mem (Crypto.BlsFp2Inverse.RISCV64.negArea (inverseBase c.cpu)) :=
    fun p h => ctx.constant p (.inl (.inr (.inr (.inr (.inr h)))))
  have one : ReadSame s.mem c.cpu.mem (Crypto.BlsFp2Inverse.RISCV64.oneArea (inverseBase c.cpu)) :=
    fun p h => ctx.constant p (.inl (.inr (.inl h)))
  refine {
    cpu := s
    pc := entry.pc
    encoded := fun i => ctx.mapped.code (.inverse i)
    placement := fun i => ctx.placement (.inverse i)
    alignedCode := fun i => ctx.mapped.aligned (.inverse i)
    returnAligned := ?_
    stackAligned := ?_
    stackAvailable := ?_
    stackRAM := ?_
    input := inputEq.symm ▸ operand_window c source
    output := outputEq.symm ▸ operand_window c target
    exponent := c.exponent
    addPool := c.addPool
    negPool := c.negPool
    pool := c.pool
    one := c.one
    inputOutput := by rw [inputEq, outputEq]; exact Operand.disjoint valid (by decide)
    inputStack := by
      rw [inputEq, stack]
      exact fun p h => Operand.outsideChild valid source h.1 h.2
    outputStack := by
      rw [outputEq, stack]
      exact fun p h => Operand.outsideChild valid target h.1 h.2
    separated := ?_
    readInput := fun p held => ctx.canRead p (c.readStack p (inputInside p (inputEq ▸ held)))
    readOutput := fun p held => ctx.canRead p (c.readStack p (outputInside p (outputEq ▸ held)))
    writeOutput := fun p held => ctx.canWrite p (c.writeStack p (outputInside p (outputEq ▸ held)))
    readStack := fun p held => ctx.canRead p (c.readStack p (child_inside c p (stack ▸ held)))
    writeStack := fun p held => ctx.canWrite p (c.writeStack p (child_inside c p (stack ▸ held)))
    readConstants := fun p held => ctx.canRead p (c.readConstants p (.inl held))
    exponentMatch := (congrArg Crypto.BlsFpNeg.Words.value
      (exp.limbs c.exponent.extent (by change 48 ≤ 48; decide))).trans c.exponentMatch
    oneMatch := (congrArg Crypto.BlsFpNeg.Words.value
      (one.limbs c.one.extent (by change 48 ≤ 48; decide))).trans c.oneMatch
    addMatch := (add.limbs c.addPool.extent (by change 48 ≤ 48; decide)).trans c.addMatch
    negMatch := (neg.limbs c.negPool.extent (by change 48 ≤ 48; decide)).trans c.negMatch
    poolMatch := (pool.limbs c.pool.extent (by change 48 ≤ 56; decide)).trans c.poolMatch
    inverseMatch := (pool.word c.pool.extent 48 (by change 48 + 8 ≤ 56; decide)).trans c.inverseMatch
    inputReduced := ?_
    ambient := c.ambient
    ambientIncludes := ?_
    ambientConstantReadOnly := fun p h => c.ambientConstantReadOnly p (.inl h)
    permissions := c.permissions.preserved ctx.permissions }
  · change (s.reg 1#5).toNat % 2 = 0
    rw [entry.link]
    exact even_link _ _ (c.mapped.aligned .wrapper) even
  · change (s.reg 2#5).toNat % 16 = 0
    rw [entry.pointers.work]
    have align := c.stackAligned
    change (c.cpu.reg 2 - 592#64).toNat % 16 = 0
    omega
  · change 1248 ≤ (s.reg 2#5).toNat
    rw [entry.pointers.work]
    have space := c.stackAvailable
    change 1840 ≤ _ at space
    change 1248 ≤ (c.cpu.reg 2 - 592#64).toNat
    omega
  · change RAMWindow (Crypto.BlsFp2Inverse.RISCV64.frame s).base 1248
    rw [stack]
    exact nestedRAM
  · intro p outputOrStack shared
    rcases shared with ⟨im, present⟩ | heldConst | inSrc
    · exact c.separated p (exclusive p outputOrStack) (parentCode p im present)
    · exact c.separated p (exclusive p outputOrStack) (.inr (.inl (.inl heldConst)))
    · rw [inputEq] at inSrc
      rcases outputOrStack with inDst | onStack
      · rw [outputEq] at inDst
        exact Operand.disjoint valid (by decide : target ≠ source) p ⟨inDst, inSrc⟩
      · exact Operand.outsideChild valid source inSrc (stack ▸ onStack)
  · change (readLimbs s.mem (s.reg 10#5)).value < _ ∧ (readLimbs s.mem (s.reg 10#5 + 48#64)).value < _
    rw [x0]
    exact canonical
  · intro p held
    apply c.ambientIncludes p
    rcases held with shared | written
    · rcases shared with ⟨im, code⟩ | const | input
      · exact .inl (parentCode p im code)
      · exact .inl (.inr (.inl (.inl const)))
      · exact .inr (.inr (inputInside p (inputEq ▸ input)))
    · exact .inr (exclusive p written)

end Crypto.BlsFp6Inverse.RISCV64
