import Proofs.BlsFpMul.RISCVStandardInvocation
import Proofs.BlsFp6Mul.RISCVViewReplay

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp6Mul.RISCV64 (view)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpMul.RISCV64.StandardCall (scope codeRegion resultRegion leftRegion rightRegion constantRegion Footprints)
open Crypto.Kzg.FrMul.RISCV64 (stackRegion)
open Crypto.BlsFpMul.RISCV64.StandardCall (poolAddress)

structure StandardMulCaller (base : Addr) (cpu : CPU) where
  pc : cpu.pc = base
  code : Crypto.Poly1305.RISCV64.loaded Crypto.BlsFpMul.Standard.riscvInstructions base cpu
  codeValid : (codeRegion base).Valid
  codeAlign : base.toNat % 2 = 0
  executable : cpu.mem.canExec base (codeRegion base).bytes = true
  regions : Footprints cpu
  separated : ∀ p, (scope base cpu).exclusive p → ¬(scope base cpu).shared p
  stackAlign : (cpu.reg 2).toNat % 16 = 0
  linkAlign : (cpu.reg 1).toNat % 2 = 0
  leftAlign : (leftRegion cpu).base.toNat % 8 = 0
  rightAlign : (rightRegion cpu).base.toNat % 8 = 0
  resultAlign : (resultRegion cpu).base.toNat % 8 = 0
  constantsAlign : (constantRegion cpu).base.toNat % 8 = 0
  leftRead : ∀ p, (leftRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  rightRead : ∀ p, (rightRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  constantsRead : ∀ p, (constantRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  resultWrite : ∀ p, (resultRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  stackRead : ∀ p, (stackRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  stackWrite : ∀ p, (stackRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  constants : readLimbs cpu.mem (poolAddress cpu) = Crypto.BlsFpNeg.modulusWords
  inverse : cpu.mem.read64 (poolAddress cpu + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  rightBound : (readLimbs cpu.mem (cpu.reg 11)).value < Crypto.BlsFpNeg.modulus

@[simp] theorem mul_view_regions (base : Addr) (cpu : CPU) :
    let inner := view (scope base cpu) cpu
    stackRegion inner = stackRegion cpu ∧ resultRegion inner = resultRegion cpu ∧
    leftRegion inner = leftRegion cpu ∧ rightRegion inner = rightRegion cpu ∧
    constantRegion inner = constantRegion cpu := by
  simp only [stackRegion, Crypto.Kzg.FrMul.RISCV64.savedStack, resultRegion, leftRegion, rightRegion, constantRegion, poolAddress,
    Crypto.BlsFp6Mul.RISCV64.view_register, Crypto.BlsFp6Mul.RISCV64.view_pc, and_self]

theorem mul_scope_view (base : Addr) (cpu : CPU) :
    scope base (view (scope base cpu) cpu) = scope base cpu := by
  simp only [scope, stackRegion, Crypto.Kzg.FrMul.RISCV64.savedStack,
    resultRegion, leftRegion, rightRegion, constantRegion, poolAddress,
    Crypto.BlsFp6Mul.RISCV64.view_register, Crypto.BlsFp6Mul.RISCV64.view_pc]

theorem mul_view_read (base : Addr) (cpu : CPU) (p : Addr)
    (held : (scope base cpu).protected p) (grant : cpu.mem.canRead p 1 = true) :
    (view (scope base cpu) cpu).mem.canRead p 1 = true := by
  rw [Crypto.BlsFp6Mul.RISCV64.view_mem, Crypto.BlsFp6Mul.RISCV64.restricted_read]
  · exact grant
  · intro i hi
    have : i = 0 := by omega
    subst i
    simpa using held

theorem mul_view_write (base : Addr) (cpu : CPU) (p : Addr)
    (held : (scope base cpu).exclusive p) (grant : cpu.mem.canWrite p 1 = true) :
    (view (scope base cpu) cpu).mem.canWrite p 1 = true := by
  rw [Crypto.BlsFp6Mul.RISCV64.view_mem, Crypto.BlsFp6Mul.RISCV64.restricted_write]
  · exact grant
  · intro i hi
    have : i = 0 := by omega
    subst i
    simpa using held

noncomputable def mulChild {base : Addr} {cpu : CPU} (h : StandardMulCaller base cpu) :
    Crypto.BlsFpMul.RISCV64.StandardCall.Invocation base := by
  let inner := view (scope base cpu) cpu
  have vr := mul_view_regions base cpu
  have shape : Footprints inner := by
    exact ⟨vr.1 ▸ h.regions.stack, vr.2.1 ▸ h.regions.result, vr.2.2.1 ▸ h.regions.left,
      vr.2.2.2.1 ▸ h.regions.right, vr.2.2.2.2 ▸ h.regions.constants,
      vr.1 ▸ vr.2.1 ▸ h.regions.resultSeparate, vr.1 ▸ vr.2.2.1 ▸ h.regions.leftSeparate,
      vr.1 ▸ vr.2.2.2.1 ▸ h.regions.rightSeparate, vr.1 ▸ vr.2.2.2.2 ▸ h.regions.constantsSeparate,
      vr.2.1 ▸ vr.2.2.1 ▸ h.regions.leftDisjoint, vr.2.1 ▸ vr.2.2.2.1 ▸ h.regions.rightDisjoint⟩
  refine {
    cpu := inner
    pc := ?_
    code := ?_
    codeValid := h.codeValid
    codeAlign := h.codeAlign
    executable := ?_
    regions := shape
    separated := ?_
    stackAlign := ?_
    linkAlign := ?_
    leftAlign := ?_
    rightAlign := ?_
    resultAlign := ?_
    constantsAlign := ?_
    permissions := ?_
    leftRead := ?_
    rightRead := ?_
    constantsRead := ?_
    resultWrite := ?_
    stackRead := ?_
    stackWrite := ?_
    constants := ?_
    inverse := ?_
    rightBound := ?_ }
  · simpa only [inner, Crypto.BlsFp6Mul.RISCV64.view_pc] using h.pc
  · simpa only [inner, Crypto.Poly1305.RISCV64.loaded, Crypto.BlsFp6Mul.RISCV64.view_mem,
      Crypto.BlsFp6Mul.RISCV64.restricted_read8] using h.code
  · change (view (scope base cpu) cpu).mem.canExec base (codeRegion base).bytes = true
    rw [Crypto.BlsFp6Mul.RISCV64.view_mem, Crypto.BlsFp6Mul.RISCV64.restricted_exec]
    · exact h.executable
    · intro i hi
      exact Or.inl (Or.inl (Crypto.ARM64.Imported.caller_region_contains_offset _ h.codeValid i hi))
  · simpa only [inner, mul_scope_view] using h.separated
  · simpa only [inner, Crypto.BlsFp6Mul.RISCV64.view_register] using h.stackAlign
  · simpa only [inner, Crypto.BlsFp6Mul.RISCV64.view_register] using h.linkAlign
  · simpa only [inner, vr.2.2.1] using h.leftAlign
  · simpa only [inner, vr.2.2.2.1] using h.rightAlign
  · simpa only [inner, vr.2.1] using h.resultAlign
  · simpa only [inner, vr.2.2.2.2] using h.constantsAlign
  · change Crypto.HMACSHA256.RISCV64.ScopedPermissions (scope base inner) inner.mem
    rw [show scope base inner = scope base cpu from mul_scope_view base cpu, Crypto.BlsFp6Mul.RISCV64.view_mem]
    exact Crypto.BlsFp6Mul.RISCV64.restricted_scope _ _
  · intro p hit
    rw [vr.2.2.1] at hit
    apply mul_view_read base cpu p
    · by_cases result : (resultRegion cpu).Contains p
      · exact .inr (.inl result)
      · exact .inl (.inr (.inr ⟨.inl hit, result⟩))
    · exact h.leftRead p hit
  · intro p hit
    rw [vr.2.2.2.1] at hit
    apply mul_view_read base cpu p
    · by_cases result : (resultRegion cpu).Contains p
      · exact .inr (.inl result)
      · exact .inl (.inr (.inr ⟨.inr hit, result⟩))
    · exact h.rightRead p hit
  · intro p hit
    rw [vr.2.2.2.2] at hit
    exact mul_view_read base cpu p (.inl (.inr (.inl hit))) (h.constantsRead p hit)
  · intro p hit
    rw [vr.2.1] at hit
    exact mul_view_write base cpu p (.inl hit) (h.resultWrite p hit)
  · intro p hit
    rw [vr.1] at hit
    exact mul_view_read base cpu p (.inr (.inr hit)) (h.stackRead p hit)
  · intro p hit
    rw [vr.1] at hit
    exact mul_view_write base cpu p (.inr hit) (h.stackWrite p hit)
  · simpa only [inner, poolAddress, Crypto.BlsFp6Mul.RISCV64.view_pc, Crypto.BlsFp6Mul.RISCV64.view_mem,
      readLimbs, Crypto.BlsFp6Mul.RISCV64.restricted_read64] using h.constants
  · simpa only [inner, poolAddress, Crypto.BlsFp6Mul.RISCV64.view_pc, Crypto.BlsFp6Mul.RISCV64.view_mem,
      Crypto.BlsFp6Mul.RISCV64.restricted_read64] using h.inverse
  · simpa only [inner, Crypto.BlsFp6Mul.RISCV64.view_register, Crypto.BlsFp6Mul.RISCV64.view_mem,
      readLimbs, Crypto.BlsFp6Mul.RISCV64.restricted_read64] using h.rightBound

theorem mulChild_seen {base : Addr} {cpu : CPU} (h : StandardMulCaller base cpu) :
    (mulChild h).cpu = view (scope base (mulChild h).cpu) cpu := by
  change view (scope base cpu) cpu = view (scope base (view (scope base cpu) cpu)) cpu
  rw [mul_scope_view]

end Crypto.BlsG1Uncompress.RISCV64
