import Proofs.BlsG2Compress.ARMSignGeometry
import Proofs.BlsG2Compress.ARMThroughBytes

namespace Crypto.BlsG2Compress.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFp12Mul.ARM64 (view view_reg view_mem view_sp view_scoped)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256 (regionSlices_disjoint)

local notation "SignInv" => Crypto.BlsFp2SignBit.ARM64.StandardCall.Invocation
local notation "pool" => Crypto.BlsFp2SignBit.ARM64.StandardCall.constantPool
local notation "component" => Crypto.BlsFp2SignBit.ARM64.StandardCall.coefficient

def signAddress (base : Address) := Callee.signBit.base base

noncomputable def signView (base : Address) (s : State) : State :=
  view (Crypto.BlsFp2SignBit.ARM64.StandardCall.scope (signAddress base) (entered .signBit s)) (entered .signBit s)

theorem sign_scope_eq (base : Address) (s : State) :
    Crypto.BlsFp2SignBit.ARM64.StandardCall.scope (signAddress base) (signView base s) = Crypto.BlsFp2SignBit.ARM64.StandardCall.scope (signAddress base) (entered .signBit s) := by
  unfold signView Crypto.BlsFp2SignBit.ARM64.StandardCall.scope
  rfl

private theorem sign_code_shared (base : Address) (s : State) (i : SignImage) (p : Address)
    (held : (Image.area base (.signBit i)).Contains p) :
    (Crypto.BlsFp2SignBit.ARM64.StandardCall.scope (signAddress base) s).shared p := by
  cases i with
  | wrapper => exact .inl held
  | sign r =>
    cases r with
    | wrapper => exact .inr (.inl held)
    | canonical => exact .inr (.inr (.inl held))
    | multiply => exact .inr (.inr (.inr (.inl held)))

private theorem sign_code_loaded {base : Address} (c : Invocation base) {s : State}
    (ctx : Context base c.cpu (entered .signBit s)) (i : SignImage) :
    (imageAt base (.signBit i)).CodeLoaded (signView base s).mem := by
  apply field_code_view (ctx.loaded (.signBit i))
  intro offset fits
  rw [sign_image_base]
  exact .inl (sign_code_shared base _ i _ (caller_region_contains_offset _ (c.validCode (.signBit i))
    _ (sign_image_size base i ▸ fits)))

private theorem sign_separated {base : Address} (c : Invocation base) {s : State}
    (geo : SignGeometry c.cpu s) (p : Address)
    (write : (Crypto.BlsFp2SignBit.ARM64.StandardCall.scope (signAddress base) s).exclusive p)
    (shared : (Crypto.BlsFp2SignBit.ARM64.StandardCall.scope (signAddress base) s).shared p) : False := by
  have whole : (scope base c.cpu).exclusive p := .inr (sign_writes_frame c geo p write)
  rcases shared with w | q | z | m | constants | source | child
  · exact c.noCodeWrite p whole ⟨.signBit .wrapper, w⟩
  · exact c.noCodeWrite p whole ⟨.signBit (.sign .wrapper), q⟩
  · exact c.noCodeWrite p whole ⟨.signBit (.sign .canonical), z⟩
  · exact c.noCodeWrite p whole ⟨.signBit (.sign .multiply), m⟩
  · exact c.noConstantWrite p whole (.inr (.inr (.inr constants)))
  · exact sign_source_separated c geo p write source
  · exact c.noConstantWrite p whole (.inr (.inr (.inl child)))

private theorem aligned_offset {base : Address} (c : Invocation base) (off : BitVec 64)
    (even : off.toNat % 8 = 0) : (c.cpu.sp - 304#64 + off).toNat % 8 = 0 := by
  have steps := Crypto.BlsFpToBytes.ARM64.StandardCall.stack_aligned_sub c.cpu.sp 304#64 (eq_of_beq c.alignedSP) (by decide)
  have exactNat := congrArg BitVec.toNat steps
  change (c.cpu.sp - 304#64).toNat &&& (2^4-1) = 0 at exactNat
  rw [Nat.and_two_pow_sub_one_eq_mod] at exactNat
  have low : (c.cpu.sp - 304#64).toNat % 8 = 0 := by omega
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), Nat.add_mod, low, even] <;> decide

attribute [local irreducible] entered in
private theorem words_at_sign (base : Address) (s : State) (p : Address) :
    readWords (signView base s).mem p = readWords (entered .signBit s).mem p := by
  rw [signView, view_mem, field_words_view]

attribute [local irreducible] entered in
private theorem word_at_sign (base : Address) (s : State) (p : Address) :
    (signView base s).mem.read64 p = (entered .signBit s).mem.read64 p := by
  rw [signView, view_mem, restricted_read64]

private theorem canonical_words (m : Arm64.Memory) (address : Address)
    (reduced : Crypto.BlsG2Neg.ValidCoordinate (Crypto.BlsFp6Neg.readFp2 m address).bytes) :
    (readWords m address).value < Crypto.BlsFpNeg.modulus ∧
      (readWords m (address + 48#64)).value < Crypto.BlsFpNeg.modulus := by
  have lo : Crypto.BlsFpNeg.Valid (readWords m address).bytes := reduced.1
  have hi : Crypto.BlsFpNeg.Valid (readWords m (address + 48#64)).bytes := reduced.2
  exact ⟨by simpa only [Crypto.BlsFpNeg.Valid, Crypto.BlsFpNeg.ofLE_words] using lo,
    by simpa only [Crypto.BlsFpNeg.Valid, Crypto.BlsFpNeg.ofLE_words] using hi⟩

attribute [local irreducible] entered

private theorem sign_read_values (base : Address) (origin s : State)
    (input : Crypto.BlsFp2SignBit.ARM64.StandardCall.inputRegion (signView base s) = affineY origin)
    (held : (entered .signBit s).mem = s.mem)
    (reduced : Crypto.BlsG2Neg.ValidCoordinate (yAt origin s).bytes) :
    (readWords (signView base s).mem (component (signView base s) false).base).value < Crypto.BlsFpNeg.modulus ∧
    (readWords (signView base s).mem (component (signView base s) true).base).value < Crypto.BlsFpNeg.modulus := by
  have data := canonical_words s.mem (affineY origin).base reduced
  change
    (readWords (signView base s).mem ((Crypto.BlsFp2SignBit.ARM64.StandardCall.inputRegion (signView base s)).base + 0#64)).value < _ ∧
    (readWords (signView base s).mem ((Crypto.BlsFp2SignBit.ARM64.StandardCall.inputRegion (signView base s)).base + 48#64)).value < _
  simpa only [input, BitVec.add_zero, words_at_sign, held] using data

set_option maxRecDepth 23000 in
set_option maxHeartbeats 8500000 in
noncomputable def signInvocation {base : Address} (c : Invocation base) {s : State}
    (atCall : Cursor base c.cpu s 164) (context : Context base c.cpu (entered .signBit s))
    (reduced : Crypto.BlsG2Neg.ValidCoordinate (yAt c.cpu s).bytes) : SignInv (signAddress base) := by
  let entry := entered .signBit s
  let narrowed := Crypto.BlsFp2SignBit.ARM64.StandardCall.scope (signAddress base) entry
  let cpu := signView base s
  have geo := sign_geometry atCall
  have call := entered_effect .signBit base s atCall.pc
  have input : Crypto.BlsFp2SignBit.ARM64.StandardCall.inputRegion cpu = affineY c.cpu := geo.input
  have output : Crypto.BlsFp2SignBit.ARM64.StandardCall.outputRegion cpu = signArea c.cpu := geo.output
  have scratch : Crypto.BlsFp2SignBit.ARM64.StandardCall.stackRegion cpu = signWork c.cpu := geo.stack
  have stack := call.stack.trans atCall.stack
  have cpuScope : Crypto.BlsFp2SignBit.ARM64.StandardCall.scope (signAddress base) cpu = narrowed := sign_scope_eq base s
  have math := affine_constants_stable context c.affineConstants
  have values := sign_read_values base c.cpu s input call.memory reduced
  have child : Crypto.BlsFp2SignBit.ARM64.StandardCall.childPool (signAddress base) =
      modulusArea base := sign_pool_eq base
  refine {
    cpu := cpu
    pc := call.pc
    live := call.live.trans atCall.live
    wrapperLoaded := sign_code_loaded c context .wrapper
    signLoaded := sign_code_loaded c context (.sign .wrapper)
    canonicalLoaded := sign_code_loaded c context (.sign .canonical)
    multiplyLoaded := sign_code_loaded c context (.sign .multiply)
    returnAligned := ?_
    stackAligned := ?_
    inputAligned := ?_
    outputAligned := ?_
    poolAligned := math.signPoolAligned
    childPoolAligned := child.symm ▸ math.modulusAligned
    wrapperValid := c.validCode (.signBit .wrapper)
    signValid := c.validCode (.signBit (.sign .wrapper))
    canonicalValid := c.validCode (.signBit (.sign .canonical))
    multiplyValid := c.validCode (.signBit (.sign .multiply))
    poolValid := math.signPoolValid
    childPoolValid := child.symm ▸ math.modulusValid
    stackValid := scratch.symm ▸ sign_work_valid c
    inputValid := input.symm ▸ sign_source_valid c
    outputValid := output.symm ▸ sign_value_valid c
    separated := fun p wrote shared => sign_separated c geo p (cpuScope ▸ wrote) (cpuScope ▸ shared)
    stackOutput := ?_
    readInput := ?_
    readPool := fun p held => field_read_view (.inl (.inr (.inr (.inr (.inr (.inl held))))))
      (context.read p (c.readConstants p (.inr (.inr (.inr held)))))
    readChildPool := fun p held => field_read_view (.inl (.inr (.inr (.inr (.inr (.inr (.inr held)))))))
      (context.read p (c.readConstants p (.inr (.inr (.inl held)))))
    readStack := fun p held => field_read_view (.inr (.inl held))
      (context.read p (c.readFrame p (sign_work_inside c p (scratch ▸ held))))
    writeStack := fun p held => field_write_view (.inl held)
      (context.write p (c.writeFrame p (sign_work_inside c p (scratch ▸ held))))
    writeOutput := fun p held => field_write_view (.inr held)
      (context.write p (c.writeFrame p (sign_value_inside c p (output ▸ held))))
    lowCanonical := values.1
    highCanonical := values.2
    modulusMatch := (words_at_sign base s (signConstantArea base).base).trans math.signPoolValue
    inverseMatch := (word_at_sign base s ((signConstantArea base).base + 48#64)).trans math.signPoolInverse
    childModulusMatch := (congrArg (readWords (signView base s).mem) (congrArg Region.base child)).trans
      ((words_at_sign base s (modulusArea base).base).trans math.modulusValue)
    childInverseMatch := (congrArg (fun a => (signView base s).mem.read64 (a + 48#64))
      (congrArg Region.base child)).trans
      ((word_at_sign base s ((modulusArea base).base + 48#64)).trans math.inverseValue)
    permissions := cpuScope.symm ▸ view_scoped _ _ }
  · change ((signView base s).readReg64 .lr).toNat % 4 = 0
    rw [signView, view_reg, call.link]
    rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2^64), Nat.add_mod, c.alignedPC] <;> decide +kernel
  · change (signView base s).spAligned = true
    rw [State.spAligned, signView, view_sp, stack,
      Crypto.BlsFpToBytes.ARM64.StandardCall.stack_aligned_sub _ _ (eq_of_beq c.alignedSP) (by decide)]
    decide
  · rw [input, affine_y_eq]
    exact aligned_offset c 96#64 (by decide)
  · rw [output, sign_area_eq]
    exact aligned_offset c 192#64 (by decide)
  · rw [scratch, output]
    exact regionSlices_disjoint _ _ _ _ _ (frame_valid c) (by decide : 1120 + 432 ≤ 1744)
      (by decide : 1744 + 8 ≤ 1856)
  · intro p held
    have access : narrowed.protected p := .inl (.inr (.inr (.inr (.inr (.inr (.inl held))))))
    exact field_read_view access (context.read p (c.readFrame p (sign_source_inside c p (input ▸ held))))

end Crypto.BlsG2Compress.ARM64
