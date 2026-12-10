import Proofs.BlsG1InSubgroup.ARMPairedFieldStage
import Proofs.Poly1305.ARM64LinkedPermissions

set_option maxRecDepth 17000

namespace Crypto.BlsG1InSubgroup.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp12Conjugate (slice_inside)
open Crypto.BlsFp2Mul (fieldRegion read_field_agree)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

theorem path_read {base : Word} {s t : State} {events}
    (path : LinkedExecution (wrapperImageAt base) s events t)
    (p : Word) (n : Nat) (read : s.mem.canRead p n = true) :
    t.mem.canRead p n = true := by
  induction path with
  | nil => exact read
  | @step s t op image events allowed _ _ _ _ ih =>
    apply ih
    cases allowed with
    | localStep form => exact Crypto.Poly1305.ARM64.local_keeps_read op form s p n read
    | call => exact read
    | pure effect => simpa only [effect.keepsMemory] using read

theorem path_write {base : Word} {s t : State} {events}
    (path : LinkedExecution (wrapperImageAt base) s events t) (p : Word) (n : Nat) :
    t.mem.canWrite p n = s.mem.canWrite p n := by
  unfold Arm64.Memory.canWrite
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp only [Arm64.Memory.allPerm, path.keeps_permissions, ih]

theorem FieldStageResult.outside_working {base : Word} {step : FieldStep} {site : Nat}
    {initial s t : State} (member : (step, site) ∈ xCalls ++ yCalls) (run : FieldStageResult step site base s t)
    (position : s.sp = initial.sp - 432#64) (valid : (fullStack initial).Valid)
    (byte : Word) (outside : ¬ (workingStack initial).Contains byte) :
    t.mem.cells byte = s.mem.cells byte := by
  have layout := List.all_eq_true.mp field_local_layout (step, site) member
  have fits : step.result.toNat + 48 ≤ 336 :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp layout).1).1
  apply run.frame byte
  · intro hit
    have place : fieldRegion (s.sp + step.result.zeroExtend 64) = _ := local_field position step.result
    rw [place, ← slice_working] at hit
    apply outside
    exact slice_inside _ _ _ (working_valid valid) (by change _ ≤ 2288; omega) (by decide) byte hit
  · intro hit
    have place : fieldScratch s = _ := field_stack position
    rw [place, ← slice_working] at hit
    apply outside
    exact slice_inside _ _ _ (working_valid valid) (by change 1952 ≤ 2288; decide) (by decide) byte hit

theorem FieldMemory.after {base : Word} {initial s t : State}
    {events} (memory : FieldMemory base initial s) (path : LinkedExecution (wrapperImageAt base) s events t) :
    FieldMemory base initial t :=
  ⟨memory.stackValid, fun a h => path_read path a 1 (memory.stackRead a h),
    fun a h => by rw [path_write path a 1]; exact memory.stackWrite a h,
    memory.inputValid, memory.inputAway, fun a h => path_read path a 1 (memory.inputRead a h),
    memory.betaValid, memory.betaAway, fun a h => path_read path a 1 (memory.betaRead a h)⟩

theorem FieldMul.Resources.after {base : Word} {initial s t : State} {events}
    (resources : FieldMul.Resources base initial s)
    (path : LinkedExecution (wrapperImageAt base) s events t)
    (frame : ∀ a, ¬ (fullStack initial).Contains a → t.mem.cells a = s.mem.cells a) :
    FieldMul.Resources base initial t := by
  open Crypto.BlsFpMul.ARM64.StandardCall in
  refine ⟨path.keeps_code resources.code, resources.imageValid, resources.imageAway,
    resources.constantsValid, resources.constantsAway,
    fun a h => path_read path a 1 (resources.constantsRead a h), ?_, ?_⟩
  · let pool := Crypto.BlsFpMul.ARM64.StandardCall.modulusRegion (productBase base)
    have bounds : (BlsFp2Mul.fieldRegion pool.base).Valid := by
      have v : pool.base.toNat + 56 ≤ 2 ^ 64 := resources.constantsValid
      change pool.base.toNat + 48 ≤ 2 ^ 64
      omega
    have same : readWords t.mem pool.base = readWords s.mem pool.base := by
      apply read_field_agree _ bounds
      intro a grant
      apply frame a
      intro stack
      exact resources.constantsAway a ⟨stack, by
        have in48 : pool.base.toNat ≤ a.toNat ∧ a.toNat < pool.base.toNat + 48 := grant
        change pool.base.toNat ≤ a.toNat ∧ a.toNat < pool.base.toNat + 56
        omega⟩
    exact same.trans resources.modulusBytes
  · rw [← resources.inverseBytes]
    apply read64_eq_of_cells
    intro j
    apply frame
    intro stack
    apply resources.constantsAway _ ⟨stack, ?_⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact Crypto.ARM64.Imported.caller_region_contains_offset _ resources.constantsValid _
      (by have := j.isLt; change 48 + j.val < 56; omega)

theorem FieldAdd.Resources.after {base : Word} {initial s t : State} {events}
    (resources : FieldAdd.Resources base initial s)
    (path : LinkedExecution (wrapperImageAt base) s events t)
    (frame : ∀ a, ¬ (fullStack initial).Contains a → t.mem.cells a = s.mem.cells a) :
    FieldAdd.Resources base initial t := by
  refine ⟨path.keeps_code resources.code, resources.imageValid, resources.imageAway,
    resources.constantsValid, resources.constantsAway,
    fun a h => path_read path a 1 (resources.constantsRead a h), resources.constantsAligned, ?_⟩
  rw [← resources.modulusBytes]
  exact read_field_agree _ resources.constantsValid (fun a h => frame a
    (fun stack => resources.constantsAway a ⟨stack, h⟩))

end Crypto.BlsG1InSubgroup.ARM64
