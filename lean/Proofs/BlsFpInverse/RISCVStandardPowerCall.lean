import Proofs.BlsFpInverse.RISCVStandardPowerMemory
import Proofs.BlsFpPow.RISCVStandardEqual

namespace Crypto.BlsFpInverse.RISCV64.Standard

open Crypto.BlsFpInverse.Standard

open Crypto.Baseline (BorrowScope Region)
open Crypto.RISCV64 (Addr CPU Access)
open Crypto.RISCV64.SailPort (RAMWindow)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFp6Mul.RISCV64 (view restrictMem restricted_scope restricted_read64 restricted_read restricted_write)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.Poly1305.RISCV64 (Replay)
open Crypto.BlsFpPow.RISCV64.Standard (ReadSame Window)

set_option maxRecDepth 18000
set_option maxHeartbeats 4500000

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

private theorem prelude_read (s : CPU) (p : Addr) (h : s.mem.canRead p 1 = true) :
    (powerEntry s).mem.canRead p 1 = true := by
  rw [power_memory, (prepare s).memory]
  exact Crypto.HMACSHA256.ARM64.writeWords_canRead _ _ _ _ _ _ h

private theorem prelude_write (s : CPU) (p : Addr) (h : s.mem.canWrite p 1 = true) :
    (powerEntry s).mem.canWrite p 1 = true := by
  have same := Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm (prelude_permissions s) (fun cap => cap.w && !cap.x) p 1
  exact same.trans h

private theorem add_aligned (base displacement : Addr) (aligned : base.toNat % 2 = 0)
    (even : displacement.toNat % 2 = 0) : (base + displacement).toNat % 2 = 0 := by
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64), Nat.add_mod, aligned, even]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4500000 in
noncomputable def powerInvocation {base : Addr} (c : Invocation base) :
    Crypto.BlsFpPow.RISCV64.Standard.Invocation (powAt base) := by
  let actual := powerEntry c.cpu
  let inner := narrowedEntry base c.cpu
  let shape := powerScope base c.cpu
  have inputExact : Crypto.BlsFpPow.RISCV64.Standard.inputArea inner = inputArea c.cpu := power_input c.cpu
  have outputExact : Crypto.BlsFpPow.RISCV64.Standard.outputArea inner = outputArea c.cpu := power_output c.cpu
  have exponentExact : Crypto.BlsFpPow.RISCV64.Standard.exponentArea inner = exponentArea base := power_exponent c
  have stackExact : Crypto.BlsFpPow.RISCV64.Standard.fullStack inner = regionSlice (frame c.cpu) 0 1008 := power_frame c.cpu
  have poolExact : Crypto.BlsFpPow.RISCV64.Standard.poolArea (powAt base) = poolArea base := rfl
  have childRead (p : Addr) (owned : shape.protected p) (h : c.cpu.mem.canRead p 1 = true) :
      inner.mem.canRead p 1 = true := by
    change (restrictMem shape actual.mem).canRead p 1 = true
    rw [byte_read owned]
    exact prelude_read c.cpu p h
  have childWrite (p : Addr) (owned : shape.exclusive p) (h : c.cpu.mem.canWrite p 1 = true) :
      inner.mem.canWrite p 1 = true := by
    change (restrictMem shape actual.mem).canWrite p 1 = true
    rw [byte_write owned]
    exact prelude_write c.cpu p h
  have stackAligned : (inner.reg 2#5).toNat % 16 = 0 := by
    change (actual.reg 2#5).toNat % 16 = 0
    rw [power_stack c.cpu, BitVec.toNat_sub]
    have fits := c.stackAvailable
    have aligned := c.stackAligned
    change ((2 ^ 64 - 112 + (c.cpu.reg 2#5).toNat) % 2 ^ 64) % 16 = 0
    omega
  have disjointPool (p : Addr) (own : (scope base c.cpu).exclusive p) :
      ¬(poolArea base).Contains p := fun h => c.separated p own (.inr (.inr (.inr (.inl h))))
  have disjointOne (p : Addr) (own : (scope base c.cpu).exclusive p) :
      ¬(oneArea base).Contains p := fun h => c.separated p own (.inr (.inr (.inr (.inr (.inl h)))))
  have disjointExp (p : Addr) (own : (scope base c.cpu).exclusive p) :
      ¬(exponentArea base).Contains p := fun h => c.separated p own (.inr (.inr (.inr (.inr (.inr (.inl h))))))
  have poolDisjoint : (frame c.cpu).Disjoint (poolArea base) :=
    fun p h => disjointPool p (.inr h.1) h.2
  have oneDisjoint : (frame c.cpu).Disjoint (oneArea base) :=
    fun p h => disjointOne p (.inr h.1) h.2
  refine {
    cpu := inner
    pc := power_pc c
    wrapper := narrowed_code c
    product := narrowed_product c
    wrapperPlacement := narrowed_pow_place c
    childPlacement := narrowed_mul_place c
    codeAligned := ?_
    childAligned := ?_
    linkAligned := ?_
    stackAligned := stackAligned
    stackAvailable := ?_
    stackRAM := ?_
    input := inputExact ▸ c.input
    output := outputExact ▸ c.output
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
  · exact add_aligned base _ c.codeAligned (by decide)
  · exact add_aligned (powAt base) _ (add_aligned base _ c.codeAligned (by decide)) (by decide)
  · change (actual.reg 1#5).toNat % 2 = 0
    rw [power_link c]
    exact add_aligned base _ c.codeAligned (by decide)
  · change 1008 ≤ (actual.reg 2#5).toNat
    rw [power_stack c.cpu, BitVec.toNat_sub]
    have enough := c.stackAvailable
    change 1008 ≤ (2 ^ 64 - 112 + (c.cpu.reg 2#5).toNat) % 2 ^ 64
    omega
  · have ptr := congrArg Region.base stackExact
    rw [ptr]
    simpa [regionSlice] using c.stackRAM.prefix (k := 1008) (by decide)
  · exact outputExact.symm ▸ inputExact.symm ▸ c.disjoint
  · exact fun p h => c.stackInput p ⟨power_spill_inside c p h.1, inputExact ▸ h.2⟩
  · exact fun p h => c.stackOutput p ⟨power_spill_inside c p h.1, outputExact ▸ h.2⟩
  · exact fun p h => disjointExp p (.inr (power_spill_inside c p h.1)) (exponentExact ▸ h.2)
  · exact fun p h => poolDisjoint p ⟨power_spill_inside c p h.1, poolExact ▸ h.2⟩
  · exact fun p h => oneDisjoint p ⟨power_spill_inside c p h.1, h.2⟩
  · exact fun p h => disjointExp p (.inl (outputExact ▸ h.1)) (exponentExact ▸ h.2)
  · exact fun p h => disjointPool p (.inl (outputExact ▸ h.1)) (poolExact ▸ h.2)
  · exact fun p h => disjointOne p (.inl (outputExact ▸ h.1)) h.2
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
    exact childRead p (.inr (.inr h)) (c.stackRead p (power_spill_inside c p h))
  · intro p h
    exact childWrite p (.inr h) (c.stackWrite p (power_spill_inside c p h))
  · intro p h
    exact childWrite p (.inl h) (c.outputWrite p (outputExact ▸ h))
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

end Crypto.BlsFpInverse.RISCV64.Standard
