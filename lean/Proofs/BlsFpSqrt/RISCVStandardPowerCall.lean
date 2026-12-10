import Proofs.BlsFpSqrt.RISCVStandardPowerMemory
import Proofs.BlsFpPow.RISCVStandardWindows

namespace Crypto.BlsFpSqrt.RISCV64.Standard

open Crypto.Baseline (BorrowScope Region)
open Crypto.RISCV64 (Addr CPU Access)
open Crypto.RISCV64.SailPort (RAMWindow)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFpSqrt.ARM64.Restricted (view restrictMem restricted_scope restricted_read64 restricted_read restricted_write)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.Poly1305.RISCV64 (Replay)
open Crypto.BlsFpPow.RISCV64.Standard (Window)

private theorem byte_read {scope : BorrowScope} {m : Arm64.Memory} {p : Addr}
    (held : scope.protected p) : (restrictMem scope m).canRead p 1 = m.canRead p 1 := by
  apply restricted_read
  intro i hi
  have zero : i = 0 := by omega
  simpa [zero] using held

private theorem byte_write {scope : BorrowScope} {m : Arm64.Memory} {p : Addr}
    (held : scope.exclusive p) : (restrictMem scope m).canWrite p 1 = m.canWrite p 1 := by
  apply restricted_write
  intro i hi
  have zero : i = 0 := by omega
  simpa [zero] using held

private theorem kept_read {b : Addr} {s t : CPU} {ops : List Crypto.Poly1305.RISCV64.Op}
    {events : List (List Access)}
    (walk : Replay Crypto.BlsFpSqrt.Standard.riscvInstructions b s ops events t) (p : Addr) (h : s.mem.canRead p 1 = true) :
    t.mem.canRead p 1 = true := by
  induction walk with
  | nil => exact h
  | @step before out op rest events _ _ _ ih =>
    exact ih (Crypto.BlsFpPow.RISCV64.Standard.Op.keeps_read (.core op) before p 1 h)

private theorem kept_write {b : Addr} {s t : CPU} {ops : List Crypto.Poly1305.RISCV64.Op}
    {events : List (List Access)}
    (walk : Replay Crypto.BlsFpSqrt.Standard.riscvInstructions b s ops events t) (p : Addr) (h : s.mem.canWrite p 1 = true) :
    t.mem.canWrite p 1 = true := by
  unfold Arm64.Memory.canWrite at *
  rw [Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm
    (Crypto.BlsFpPow.RISCV64.Standard.Replay.keeps_perm walk) (fun cap => cap.w && !cap.x)]
  exact h

private theorem constant_disjoint {base : Addr} (c : Invocation base) (r : Region)
    (pool : ∀ p, r.Contains p → (scope base c.cpu).shared p) : (frame c.cpu).Disjoint r :=
  fun p h => c.separated p (.inr h.1) (pool p h.2)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4500000 in
noncomputable def powerInvocation {base : Addr} (c : Invocation base) {events : List (List Access)}
    (walk : Replay Crypto.BlsFpSqrt.Standard.riscvInstructions base c.cpu (entry ++ [call 0]) events (powerEntry base c.cpu)) :
    Crypto.BlsFpPow.RISCV64.Standard.Invocation (calleeBase base 0) := by
  let actual := powerEntry base c.cpu
  let inner := narrowedEntry base c.cpu
  let shape := powerScope base c.cpu
  have inputExact : Crypto.BlsFpPow.RISCV64.Standard.inputArea inner = inputArea c.cpu := power_input c
  have outputExact : Crypto.BlsFpPow.RISCV64.Standard.outputArea inner = candidateArea c.cpu := power_output c
  have exponentExact : Crypto.BlsFpPow.RISCV64.Standard.exponentArea inner = exponentArea base := power_exponent c
  have stackExact : Crypto.BlsFpPow.RISCV64.Standard.fullStack inner = regionSlice (frame c.cpu) 0 1008 := power_frame c
  have poolExact := power_pool base
  have childRead (p : Addr) (owned : shape.protected p) (h : c.cpu.mem.canRead p 1 = true) :
      inner.mem.canRead p 1 = true := by
    change (restrictMem shape actual.mem).canRead p 1 = true
    rw [byte_read owned]
    exact kept_read walk p h
  have childWrite (p : Addr) (owned : shape.exclusive p) (h : c.cpu.mem.canWrite p 1 = true) :
      inner.mem.canWrite p 1 = true := by
    change (restrictMem shape actual.mem).canWrite p 1 = true
    rw [byte_write owned]
    exact kept_write walk p h
  have stackAligned : (inner.reg 2#5).toNat % 16 = 0 := by
    change (actual.reg 2#5).toNat % 16 = 0
    rw [power_stack c, BitVec.toNat_sub]
    have fits := c.stackAvailable
    have aligned := c.stackAligned
    change ((2 ^ 64 - 208 + (c.cpu.reg 2#5).toNat) % 2 ^ 64) % 16 = 0
    omega
  have poolDisjoint := constant_disjoint c (poolArea base) (fun p h => .inr (.inr (.inr (.inl h))))
  have oneDisjoint := constant_disjoint c (oneArea base) (fun p h => .inr (.inr (.inr (.inr (.inl h)))))
  have expDisjoint := constant_disjoint c (exponentArea base) (fun p h => .inr (.inr (.inl h)))
  have validOut : Window (Crypto.BlsFpPow.RISCV64.Standard.outputArea inner) := by
    rw [outputExact]
    refine ⟨regionSlice_valid _ _ _ c.frame_valid (by change 1008 + 48 ≤ 1216; decide), ?_, ?_⟩
    · rw [candidate_address]
      have alt : (c.cpu.reg 2#5 - 208#64).toNat % 16 = 0 := by
        change (actual.reg 2#5).toNat % 16 = 0 at stackAligned
        rwa [power_stack c] at stackAligned
      omega
    · exact c.stackRAM.offset (k := 1008) (size := 48) (by decide) (by decide)
  refine {
    cpu := inner
    pc := rfl
    wrapper := narrowed_code c
    product := narrowed_product c
    wrapperPlacement := narrowed_pow_place c walk
    childPlacement := narrowed_mul_place c walk
    codeAligned := ?_
    childAligned := ?_
    linkAligned := ?_
    stackAligned := stackAligned
    stackAvailable := ?_
    stackRAM := ?_
    input := inputExact ▸ c.input
    output := validOut
    exponent := exponentExact ▸ c.literal
    pool := poolExact ▸ c.pool
    one := c.one
    aliases := ?_
    stackInput := ?_
    stackOutput := ?_
    stackExponent := ?_
    stackPool := ?_
    stackOne := ?_
    outputExponent := ?_
    outputPool := ?_
    outputOne := ?_
    separated := power_separated c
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
    permissions := restricted_scope shape actual.mem }
  · unfold calleeBase
    rw [BitVec.toNat_add]
    have aligned := c.codeAligned
    change ((base.toNat + (BitVec.ofInt 64 (targetDelta 0)).toNat) % 2 ^ 64) % 2 = 0
    have even : (BitVec.ofInt 64 (targetDelta 0)).toNat % 2 = 0 := by decide +kernel
    omega
  · rw [child_base]
    unfold calleeBase
    rw [BitVec.toNat_add]
    have aligned := c.codeAligned
    change ((base.toNat + (BitVec.ofInt 64 (targetDelta 1)).toNat) % 2 ^ 64) % 2 = 0
    have even : (BitVec.ofInt 64 (targetDelta 1)).toNat % 2 = 0 := by decide +kernel
    omega
  · change (actual.reg 1#5).toNat % 2 = 0
    rw [power_link c, BitVec.toNat_add]
    have aligned := c.codeAligned
    change ((base.toNat + 48) % 2 ^ 64) % 2 = 0
    omega
  · change 1008 ≤ (actual.reg 2#5).toNat
    rw [power_stack c, BitVec.toNat_sub]
    have enough := c.stackAvailable
    change 1008 ≤ (2 ^ 64 - 208 + (c.cpu.reg 2#5).toNat) % 2 ^ 64
    omega
  · have ptr := congrArg Region.base stackExact
    rw [ptr]
    simpa [regionSlice] using c.stackRAM.prefix (k := 1008) (by decide)
  · intro p h
    exact c.stackInput p ⟨power_output_inside c p h.1, inputExact ▸ h.2⟩
  · intro p h
    exact c.stackInput p ⟨power_frame_inside c p h.1, inputExact ▸ h.2⟩
  · rw [stackExact, outputExact]
    exact regionSlices_disjoint _ _ _ _ _ c.frame_valid (by decide) (by change 1008 + 48 ≤ 1216; decide)
  · exact fun p h => expDisjoint p ⟨power_frame_inside c p h.1, exponentExact ▸ h.2⟩
  · exact fun p h => poolDisjoint p ⟨power_frame_inside c p h.1, poolExact ▸ h.2⟩
  · exact fun p h => oneDisjoint p ⟨power_frame_inside c p h.1, h.2⟩
  · exact fun p h => expDisjoint p ⟨power_output_inside c p h.1, exponentExact ▸ h.2⟩
  · exact fun p h => poolDisjoint p ⟨power_output_inside c p h.1, poolExact ▸ h.2⟩
  · exact fun p h => oneDisjoint p ⟨power_output_inside c p h.1, h.2⟩
  · intro p h
    have inside : shape.protected p := by
      by_cases write : (Crypto.BlsFpPow.RISCV64.Standard.outputArea actual).Contains p
      · exact .inr (.inl write)
      · exact .inl (.inr (.inr (.inr (.inr (.inr ⟨h, write⟩)))))
    exact childRead p inside (c.inputRead p (inputExact ▸ h))
  · intro p h
    exact childRead p (.inl (.inr (.inr (.inr (.inr (.inl h)))))) (c.exponentRead p (exponentExact ▸ h))
  · intro p h
    exact childRead p (.inl (.inr (.inr (.inl h)))) (c.poolRead p (poolExact ▸ h))
  · intro p h
    exact childRead p (.inl (.inr (.inr (.inr (.inl h))))) (c.oneRead p h)
  · intro p h
    exact childRead p (.inr (.inr h)) (c.stackRead p (power_frame_inside c p h))
  · intro p h
    exact childWrite p (.inr h) (c.stackWrite p (power_frame_inside c p h))
  · intro p h
    exact childWrite p (.inl h) (c.stackWrite p (power_output_inside c p h))
  · rw [poolExact, narrowed_field c _ c.pool.extent (by change 48 ≤ 56; decide) poolDisjoint]
    exact c.poolMatch
  · rw [poolExact]
    change (restrictMem shape actual.mem).read64 ((poolArea base).base + 48#64) = _
    rw [restricted_read64]
    have same : ReadSame actual.mem c.cpu.mem (poolArea base) :=
      fun p h => prelude_bytes c p (fun own => poolDisjoint p ⟨own, h⟩)
    rw [same.word c.pool.extent 48 (by change 48 + 8 ≤ 56; decide)]
    exact c.inverseMatch
  · change (readLimbs (narrowedEntry base c.cpu).mem (oneArea base).base).value = _
    rw [narrowed_field c _ c.one.extent (by change 48 ≤ 48; decide) oneDisjoint]
    exact c.oneMatch
  · rw [inputExact, narrowed_field c _ c.input.extent (by change 48 ≤ 48; decide) c.stackInput]
    exact c.inputReduced

end Crypto.BlsFpSqrt.RISCV64.Standard
