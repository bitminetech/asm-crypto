import Proofs.BlsG2MulNegX.ARMEntry
import Proofs.BlsG2MulNegX.ARMResources
import Proofs.BlsG2Add.ARMWindows

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG2MulNegX.ARM64
open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsG2Double (pointRegion)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFp2Mul (fieldRegion read_field_agree)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.Kzg.FrMul (pack)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions read64_eq_of_cells)
open Crypto.Poly1305.ARM64 (local_codeLoaded)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.BlsG2Add.ARM64 (constantPool squaredPool squarePool constantsAt Context)

open Crypto.BlsG2Mul.ARM64 (oneRegion addBase)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)

theorem LinkedExecution.keeps_read {base : Word} {s t : Arm64.State} {events : List InstructionObservation}
    (path : LinkedExecution base s events t) (p : Word) (n : Nat) (read : s.mem.canRead p n = true) :
    t.mem.canRead p n = true := by
  induction path with
  | nil => exact read
  | step allowed _ _ _ _ ih =>
    apply ih
    cases allowed with
    | localStep op => exact BlsFp6Mul.ARM64.local_readable _ op _ p n read
    | call => exact read
    | pure valid => simpa only [valid.keepsMemory] using read

variable {base : Word} {s t : State} {ev : List InstructionObservation}

structure Stable (c : Invocation base) (s : State) : Prop where
  perms : ∀ p, s.mem.perm p = c.cpu.mem.perm p
  readable : ∀ p n, c.cpu.mem.canRead p n = true → s.mem.canRead p n = true
  code : ∀ i, (imageAt base i).CodeLoaded s.mem
  input : ∀ i p, (source base c.cpu i).Contains p → s.mem.cells p = c.cpu.mem.cells p

variable {c : Invocation base}

theorem stable (path : LinkedExecution base c.cpu ev s)
    (same : ∀ p, ¬(scopeAt base c.cpu).exclusive p → s.mem.cells p = c.cpu.mem.cells p) : Stable c s :=
  ⟨path.keeps_permissions, LinkedExecution.keeps_read path, fun i => path.keeps_code (c.code i),
    fun i p hit => same p (by rintro ⟨j,inside⟩; exact c.immutable j i p ⟨inside,hit⟩)⟩

theorem Stable.context (a : Stable c s) : Context (addBase (mulBase base)) c.cpu s := by
  have field : (fieldRegion (constantPool (addBase (mulBase base))).base).Valid := by
    have fit := (c.sourceValid .modulus)
    change (constantPool (addBase (mulBase base))).base.toNat + 56 ≤ 2^64 at fit
    change (constantPool (addBase (mulBase base))).base.toNat + 48 ≤ 2^64
    omega
  refine ⟨a.perms,
    a.readable, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← c.modulusMatches]
    apply read_field_agree _ field
    intro p inside
    apply a.input .modulus p
    change _ ∧ p.toNat < (constantPool (addBase (mulBase base))).base.toNat + 48 at inside
    exact ⟨inside.1, by change p.toNat < (constantPool (addBase (mulBase base))).base.toNat + 56; omega⟩
  · rw [← c.inverseMatches]
    apply read64_eq_of_cells
    intro i
    apply a.input .modulus _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ (c.sourceValid .modulus) _ (by change 48 + i.val < 56; have := i.isLt; omega)
  · rw [← c.squaredMatches]
    apply congrArg pack
    exact BlsFp2Mul.ARM64.readWords_of_cells _ _ (c.sourceValid .squared) (a.input .squared)

  · intro op
    rw [← c.squareModuli op]
    have sameRegion : fieldRegion (squarePool (addBase (mulBase base)) op).base = BlsFp12Conjugate.slice (squarePool (addBase (mulBase base)) op) 0 48 := by
      simp [fieldRegion, BlsFp12Conjugate.slice]
    apply read_field_agree _
    · rw [sameRegion]
      exact BlsFp12Conjugate.slice_valid _ _ _ (c.sourceValid (.square op)) (by cases op <;> first | exact (by decide : 48 ≤ 48) | exact (by decide : 48 ≤ 56)) (by decide)
    · intro p held
      apply a.input (.square op) p
      rw [sameRegion] at held
      exact BlsFp12Conjugate.slice_inside _ _ _ (c.sourceValid (.square op))
        (by cases op <;> first | exact (by decide : 48 ≤ 48) | exact (by decide : 48 ≤ 56)) (by decide) p held
  · rw [← c.squareInverse]
    apply read64_eq_of_cells
    intro i
    apply a.input (.square .multiply) _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ (c.sourceValid (.square .multiply)) _ (by change 48 + i.val < 56; have := i.isLt; omega)


theorem Stable.constant (a : Stable c s) (i : Input) (size : 48 ≤ (source base c.cpu i).bytes) :
    readWords s.mem (source base c.cpu i).base = readWords c.cpu.mem (source base c.cpu i).base := by
  have same : fieldRegion (source base c.cpu i).base = slice (source base c.cpu i) 0 48 := by
    simp [fieldRegion,slice]
  apply read_field_agree _
  · rw [same]
    exact slice_valid _ _ _ (c.sourceValid i) size (by decide)
  · intro p hit
    rw [same] at hit
    exact a.input i _ (slice_inside _ _ _ (c.sourceValid i) size (by decide) p hit)

theorem Stable.scalar (a : Stable c s) :
    (Crypto.P256.ModAdd.ARM64.readLimbs s.mem (parameter base)).value = EthLib.Cryptography.Bls.blsX := by
  have limb (offset : Nat) (fit : offset + 8 ≤ 32) :
      s.mem.read64 (parameter base + BitVec.ofNat 64 offset) =
        c.cpu.mem.read64 (parameter base + BitVec.ofNat 64 offset) := by
    apply read64_eq_of_cells
    intro i
    apply a.input .scalar
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ (c.sourceValid .scalar) _ (by change offset + i.val < 32; omega)
  have first := limb 0 (by decide)
  change s.mem.read64 (parameter base + 0#64) = c.cpu.mem.read64 (parameter base + 0#64) at first
  rw [BitVec.add_zero] at first
  rw [← c.parameterMatches]
  unfold Crypto.P256.ModAdd.ARM64.readLimbs
  rw [first, limb 8 (by decide), limb 16 (by decide), limb 24 (by decide)]

namespace Invocation
variable (c : Invocation base)

theorem frame_eq : frame c.cpu = slice (stackRegion c.cpu) 3264 96 := by
  change Region.mk (c.cpu.sp-96#64) 96 = Region.mk (c.cpu.sp-3360#64+3264#64) 96
  congr 1
  bv_omega

theorem frame_valid : (frame c.cpu).Valid := by
  rw [c.frame_eq]
  exact slice_valid _ _ _ (c.destValid .stack) (by change _ ≤ 3360; decide) (by decide)

theorem frame_inside (p : Word) (hit : (frame c.cpu).Contains p) : (stackRegion c.cpu).Contains p := by
  rw [c.frame_eq] at hit
  exact slice_inside _ 3264 96 (c.destValid .stack) (by change _ ≤ 3360; decide) (by decide) p hit

theorem frame_aligned : (c.cpu.sp-96#64) &&& 15#64 = 0#64 :=
  BlsG2Add.ARM64.aligned_sub c.cpu.sp 96#64 (beq_iff_eq.mp c.aligned) (by decide)

theorem saves (i : Fin 12) :
    c.cpu.mem.canWrite (c.cpu.sp-96#64+BitVec.ofNat 64 (8 * i.val)) 8 = true :=
  caller_region_write _ _ c.frame_valid (fun p hit => c.writes .stack p (c.frame_inside p hit))
    _ _ (by change 8 * i.val + 8 ≤ 96; omega)

theorem entry : FirstCall base c.cpu (first c.cpu) :=
  enter_mul c.pc c.live (c.code .wrapper) (start_effect c.cpu c.aligned c.frame_aligned c.saves)

theorem outside_frame {u : State} (h : FirstCall base c.cpu u)
    (p : Word) (away : ¬(frame c.cpu).Contains p) : u.mem.cells p = c.cpu.mem.cells p := by
  rw [h.memory]
  exact writeWords_outside _ _ _ _ _ (caller_outside_delta _ c.frame_valid p away)

theorem initial {u : State} (h : FirstCall base c.cpu u) : Stable c u :=
  stable h.path (fun p away => c.outside_frame h p (fun hit => away ⟨.stack,c.frame_inside p hit⟩))

include c in
theorem mul_aligned : (mulBase base).toNat % 8 = 0 := by
  unfold mulBase
  rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),Nat.add_mod,c.alignedBase]
  decide

include c in
theorem parameter_aligned : (parameter base).toNat % 8 = 0 := by
  unfold parameter
  rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),Nat.add_mod,c.alignedBase]
  decide

end Invocation

end Crypto.BlsG2MulNegX.ARM64
