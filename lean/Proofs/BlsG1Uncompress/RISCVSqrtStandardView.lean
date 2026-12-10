import Proofs.BlsG1Uncompress.RISCVSqrtStandardRestore
import Proofs.BlsFp6Mul.RISCVViewReplay

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.Baseline (BorrowScope Region)
open Crypto.RISCV64 (Addr CPU)
open Crypto.RISCV64.SailPort (ChunkCodePlacement RAMWindow)
open Crypto.Poly1305.RISCV64 (loaded)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.BlsFpPow.RISCV64.Standard (Window)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFpSqrt.RISCV64.Standard
open Crypto.BlsFpSqrt (exponent)
open Crypto.BlsFp6Mul.RISCV64 (view)

structure StandardSqrtCaller (base : Addr) (cpu : CPU) where
  pc : cpu.pc = base
  codeAligned : base.toNat % 2 = 0
  image : ∀ (i : Image), loaded i.bytes (i.address base) cpu
  imagePlacement : ∀ (i : Image), ChunkCodePlacement i.bytes (i.address base) cpu.mem
  powerImage : Crypto.BlsFpPow.RISCV64.Standard.Code (calleeBase base 0) cpu
  powerPlacement : ChunkCodePlacement Crypto.BlsFpPow.Standard.riscvInstructions (calleeBase base 0) cpu.mem
  returnAligned : (cpu.reg 1#5).toNat % 2 = 0
  stackAligned : (cpu.reg 2#5).toNat % 16 = 0
  stackAvailable : 1216 ≤ (cpu.reg 2#5).toNat
  stackRAM : RAMWindow (frame cpu).base 1216
  input : Window (inputArea cpu)
  output : Window (outputArea cpu)
  literal : Window (exponentArea base)
  pool : Window (poolArea base)
  one : Window (oneArea base)
  aliases : (outputArea cpu).Disjoint (inputArea cpu)
  stackInput : (frame cpu).Disjoint (inputArea cpu)
  stackOutput : (frame cpu).Disjoint (outputArea cpu)
  separated : ∀ p, (scope base cpu).exclusive p → ¬(scope base cpu).shared p
  inputRead : ∀ p, (inputArea cpu).Contains p → cpu.mem.canRead p 1 = true
  stackRead : ∀ p, (frame cpu).Contains p → cpu.mem.canRead p 1 = true
  stackWrite : ∀ p, (frame cpu).Contains p → cpu.mem.canWrite p 1 = true
  outputWrite : ∀ p, (outputArea cpu).Contains p → cpu.mem.canWrite p 1 = true
  exponentRead : ∀ p, (exponentArea base).Contains p → cpu.mem.canRead p 1 = true
  oneRead : ∀ p, (oneArea base).Contains p → cpu.mem.canRead p 1 = true
  poolRead : ∀ p, (poolArea base).Contains p → cpu.mem.canRead p 1 = true
  exponentMatch : (readLimbs cpu.mem (exponentArea base).base).value = exponent
  oneMatch : (readLimbs cpu.mem (oneArea base).base).value = Crypto.BlsFpPow.montgomeryOne
  poolMatch : readLimbs cpu.mem (poolArea base).base = modulusWords
  inverseMatch : cpu.mem.read64 ((poolArea base).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  inputReduced : inputValue cpu < modulus


@[simp] theorem sqrt_view_regions (base : Addr) (cpu : CPU) :
    let inner := view (scope base cpu) cpu
    inputArea inner = inputArea cpu ∧ outputArea inner = outputArea cpu ∧ frame inner = frame cpu := by
  simp only [inputArea, outputArea, frame, Crypto.HMACSHA256.stackRegion,
    Crypto.BlsFp6Mul.RISCV64.view_register, and_self]

theorem sqrt_scope_view (base : Addr) (cpu : CPU) : scope base (view (scope base cpu) cpu) = scope base cpu := by
  simp only [scope, inputArea, outputArea, frame, Crypto.HMACSHA256.stackRegion,
    Crypto.BlsFp6Mul.RISCV64.view_register]

theorem sqrt_view_read (base : Addr) (cpu : CPU) (p : Addr)
    (held : (scope base cpu).protected p) (grant : cpu.mem.canRead p 1 = true) :
    (view (scope base cpu) cpu).mem.canRead p 1 = true := by
  rw [Crypto.BlsFp6Mul.RISCV64.view_mem, Crypto.BlsFp6Mul.RISCV64.restricted_read]
  · exact grant
  · intro i hi
    have : i = 0 := by omega
    subst i
    simpa using held

theorem sqrt_view_write (base : Addr) (cpu : CPU) (p : Addr)
    (held : (scope base cpu).exclusive p) (grant : cpu.mem.canWrite p 1 = true) :
    (view (scope base cpu) cpu).mem.canWrite p 1 = true := by
  rw [Crypto.BlsFp6Mul.RISCV64.view_mem, Crypto.BlsFp6Mul.RISCV64.restricted_write]
  · exact grant
  · intro i hi
    have : i = 0 := by omega
    subst i
    simpa using held

theorem sqrt_view_placement (base : Addr) (cpu : CPU) (bytes : List (Array UInt8)) (address : Addr)
    (given : ChunkCodePlacement bytes address cpu.mem)
    (held : ∀ i < byteLength bytes + 2, (scope base cpu).protected (address + BitVec.ofNat 64 i)) :
    ChunkCodePlacement bytes address (view (scope base cpu) cpu).mem := by
  refine ⟨given.window, ?_, given.packed⟩
  rw [Crypto.BlsFp6Mul.RISCV64.view_mem, Crypto.BlsFp6Mul.RISCV64.restricted_exec held]
  exact given.executable


noncomputable def sqrtChild {base : Addr} {cpu : CPU} (h : StandardSqrtCaller base cpu) :
    Crypto.BlsFpSqrt.RISCV64.Standard.Invocation base := by
  let inner := view (scope base cpu) cpu
  have vr := sqrt_view_regions base cpu
  refine {
    cpu := inner
    pc := ?_
    codeAligned := h.codeAligned
    image := ?_
    imagePlacement := ?_
    powerImage := ?_
    powerPlacement := ?_
    returnAligned := ?_
    stackAligned := ?_
    stackAvailable := ?_
    stackRAM := ?_
    input := ?_
    output := ?_
    literal := h.literal
    pool := h.pool
    one := h.one
    aliases := ?_
    stackInput := ?_
    stackOutput := ?_
    separated := ?_
    inputRead := ?_
    stackRead := ?_
    stackWrite := ?_
    outputWrite := ?_
    exponentRead := ?_
    oneRead := ?_
    poolRead := ?_
    exponentMatch := ?_
    oneMatch := ?_
    poolMatch := ?_
    inverseMatch := ?_
    inputReduced := ?_
    permissions := ?_ }
  · simpa only [inner, Crypto.BlsFp6Mul.RISCV64.view_pc] using h.pc
  · intro i
    simpa only [inner, loaded, Crypto.BlsFp6Mul.RISCV64.view_mem,
      Crypto.BlsFp6Mul.RISCV64.restricted_read8] using h.image i
  · intro i
    apply sqrt_view_placement base cpu i.bytes (i.address base) (h.imagePlacement i)
    intro j fits
    have valid : (imageArea base i).Valid := (h.imagePlacement i).window.noWrap
    exact .inl (.inl ⟨i, caller_region_contains_offset _ valid j fits⟩)
  · simpa only [inner, Crypto.BlsFpPow.RISCV64.Standard.Code, loaded, Crypto.BlsFp6Mul.RISCV64.view_mem,
      Crypto.BlsFp6Mul.RISCV64.restricted_read8] using h.powerImage
  · apply sqrt_view_placement base cpu _ _ h.powerPlacement
    intro j fits
    have valid : (powerArea base).Valid := h.powerPlacement.window.noWrap
    exact .inl (.inr (.inl (caller_region_contains_offset _ valid j fits)))
  · simpa only [inner, Crypto.BlsFp6Mul.RISCV64.view_register] using h.returnAligned
  · simpa only [inner, Crypto.BlsFp6Mul.RISCV64.view_register] using h.stackAligned
  · simpa only [inner, Crypto.BlsFp6Mul.RISCV64.view_register] using h.stackAvailable
  · simpa only [inner, vr.2.2] using h.stackRAM
  · simpa only [inner, vr.1] using h.input
  · simpa only [inner, vr.2.1] using h.output
  · simpa only [inner, vr.1, vr.2.1] using h.aliases
  · simpa only [inner, vr.1, vr.2.2] using h.stackInput
  · simpa only [inner, vr.2.1, vr.2.2] using h.stackOutput
  · simpa only [inner, sqrt_scope_view] using h.separated
  · intro p hit
    rw [vr.1] at hit
    apply sqrt_view_read base cpu p
    · by_cases out : (outputArea cpu).Contains p
      · exact .inr (.inl out)
      · exact .inl (.inr (.inr (.inr (.inr (.inr ⟨hit, out⟩)))))
    · exact h.inputRead p hit
  · intro p hit
    rw [vr.2.2] at hit
    exact sqrt_view_read base cpu p (.inr (.inr hit)) (h.stackRead p hit)
  · intro p hit
    rw [vr.2.2] at hit
    exact sqrt_view_write base cpu p (.inr hit) (h.stackWrite p hit)
  · intro p hit
    rw [vr.2.1] at hit
    exact sqrt_view_write base cpu p (.inl hit) (h.outputWrite p hit)
  · intro p hit
    exact sqrt_view_read base cpu p (.inl (.inr (.inr (.inl hit)))) (h.exponentRead p hit)
  · intro p hit
    exact sqrt_view_read base cpu p (.inl (.inr (.inr (.inr (.inr (.inl hit)))))) (h.oneRead p hit)
  · intro p hit
    exact sqrt_view_read base cpu p (.inl (.inr (.inr (.inr (.inl hit))))) (h.poolRead p hit)
  · simpa only [inner, Crypto.BlsFp6Mul.RISCV64.view_mem, readLimbs,
      Crypto.BlsFp6Mul.RISCV64.restricted_read64] using h.exponentMatch
  · simpa only [inner, Crypto.BlsFp6Mul.RISCV64.view_mem, readLimbs,
      Crypto.BlsFp6Mul.RISCV64.restricted_read64] using h.oneMatch
  · simpa only [inner, Crypto.BlsFp6Mul.RISCV64.view_mem, readLimbs,
      Crypto.BlsFp6Mul.RISCV64.restricted_read64] using h.poolMatch
  · simpa only [inner, Crypto.BlsFp6Mul.RISCV64.view_mem,
      Crypto.BlsFp6Mul.RISCV64.restricted_read64] using h.inverseMatch
  · simpa only [inner, inputValue, vr.1, Crypto.BlsFp6Mul.RISCV64.view_mem, readLimbs,
      Crypto.BlsFp6Mul.RISCV64.restricted_read64] using h.inputReduced
  · change ScopedPermissions (scope base inner) inner.mem
    rw [show scope base inner = scope base cpu from sqrt_scope_view base cpu, Crypto.BlsFp6Mul.RISCV64.view_mem]
    exact Crypto.BlsFp6Mul.RISCV64.restricted_scope _ _

theorem sqrtChild_seen {base : Addr} {cpu : CPU} (h : StandardSqrtCaller base cpu) :
    (sqrtChild h).cpu = view (scope base (sqrtChild h).cpu) cpu := by
  change view (scope base cpu) cpu = view (scope base (view (scope base cpu) cpu)) cpu
  rw [sqrt_scope_view]

end Crypto.BlsG1Uncompress.RISCV64
