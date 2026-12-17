import Proofs.BlsG2Uncompress.ARMSignGeometry

set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
namespace Crypto.BlsG2Uncompress.ARM64

open Crypto.BlsG2Compress.ARM64 (field_code_view field_words_view field_read_view field_write_view)
open Crypto.BlsFp2SignBit.ARM64.StandardCall (inputRegion outputRegion stackRegion)
abbrev SignImage := Crypto.BlsFp2SignBit.ARM64.StandardCall.Image
open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFp12Mul.ARM64 (view view_reg view_mem view_sp view_scoped)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256 (regionSlices_disjoint)

local notation "SignInv" => Crypto.BlsFp2SignBit.ARM64.StandardCall.Invocation
local notation "pool" => Crypto.BlsFp2SignBit.ARM64.StandardCall.constantPool
local notation "component" => Crypto.BlsFp2SignBit.ARM64.StandardCall.coefficient

private theorem fold_size (items : List (Array UInt8)) (start : Array UInt8) :
    (items.foldl (· ++ ·) start).size = items.foldl (fun n bytes => n + bytes.size) start.size := by
  induction items generalizing start with
  | nil => rfl
  | cons first rest next => simp only [List.foldl_cons, next, Array.size_append]

private theorem routine_size (base : Address) (items : List (Array UInt8)) :
    (Crypto.Poly1305.ARM64.routineImage items base).code.length =
      items.foldl (fun n bytes => n + bytes.size) 0 := by
  simp [Crypto.Poly1305.ARM64.routineImage, Crypto.HMACSHA256.ARM64.programAt, fold_size]

theorem sign_image_base (base : Address) (i : SignImage) :
    (imageAt base (.sign i)).base = (codeArea base (.sign i)).base := by
  cases i with
  | wrapper => rfl
  | sign r => cases r <;> rfl

theorem sign_image_size (base : Address) (i : SignImage) :
    (imageAt base (.sign i)).code.length = (codeArea base (.sign i)).bytes := by
  cases i with
  | wrapper => exact (routine_size _ _).trans (by change _ = 168; decide +kernel)
  | sign r =>
    cases r
    · exact (routine_size _ _).trans (by change _ = 164; decide +kernel)
    · exact (routine_size _ _).trans (by change _ = 92; decide +kernel)
    · exact (routine_size _ _).trans (by change _ = 1824; decide +kernel)

noncomputable def signView (base : Address) (s : State) : State :=
  view (Crypto.BlsFp2SignBit.ARM64.StandardCall.scope (signAt base) (entered .sign s)) (entered .sign s)

theorem sign_scope_eq (base : Address) (s : State) :
    Crypto.BlsFp2SignBit.ARM64.StandardCall.scope (signAt base) (signView base s) = Crypto.BlsFp2SignBit.ARM64.StandardCall.scope (signAt base) (entered .sign s) := by
  unfold signView Crypto.BlsFp2SignBit.ARM64.StandardCall.scope
  rfl

private theorem sign_code_shared (base : Address) (s : State) (i : SignImage) (p : Address)
    (held : (codeArea base (.sign i)).Contains p) :
    (Crypto.BlsFp2SignBit.ARM64.StandardCall.scope (signAt base) s).shared p := by
  cases i with
  | wrapper => exact .inl held
  | sign r =>
    cases r with
    | wrapper => exact .inr (.inl held)
    | canonical => exact .inr (.inr (.inl held))
    | multiply => exact .inr (.inr (.inr (.inl held)))

private theorem sign_code_loaded {base : Address} (c : Invocation base) {s : State}
    (ctx : Context base c.cpu (entered .sign s)) (i : SignImage) :
    (imageAt base (.sign i)).CodeLoaded (signView base s).mem := by
  apply field_code_view (ctx.loaded (.sign i))
  intro offset fits
  rw [sign_image_base]
  exact .inl (sign_code_shared base _ i _ (caller_region_contains_offset _ (c.validCode (.sign i))
    _ (sign_image_size base i ▸ fits)))

attribute [local irreducible] entered in
private theorem words_at_sign (base : Address) (s : State) (p : Address) :
    readWords (signView base s).mem p = readWords (entered .sign s).mem p := by
  rw [signView, view_mem, field_words_view]

attribute [local irreducible] entered in
private theorem word_at_sign (base : Address) (s : State) (p : Address) :
    (signView base s).mem.read64 p = (entered .sign s).mem.read64 p := by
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
    (input : Crypto.BlsFp2SignBit.ARM64.StandardCall.inputRegion (signView base s) = yArea origin)
    (held : (entered .sign s).mem = s.mem)
    (reduced : Crypto.BlsG2Neg.ValidCoordinate (Crypto.BlsFp6Neg.readFp2 s.mem (yArea origin).base).bytes) :
    (readWords (signView base s).mem (component (signView base s) false).base).value < Crypto.BlsFpNeg.modulus ∧
    (readWords (signView base s).mem (component (signView base s) true).base).value < Crypto.BlsFpNeg.modulus := by
  have data := canonical_words s.mem (yArea origin).base reduced
  change
    (readWords (signView base s).mem ((Crypto.BlsFp2SignBit.ARM64.StandardCall.inputRegion (signView base s)).base + 0#64)).value < _ ∧
    (readWords (signView base s).mem ((Crypto.BlsFp2SignBit.ARM64.StandardCall.inputRegion (signView base s)).base + 48#64)).value < _
  simpa only [input, BitVec.add_zero, words_at_sign, held] using data

noncomputable def signInvocation {base : Address} (c : Invocation base) {s : State}
    (atCall : Cursor base c.cpu s CallSite.sign.start) (context : Context base c.cpu (entered .sign s))
    (reduced : Crypto.BlsG2Neg.ValidCoordinate (Crypto.BlsFp6Neg.readFp2 s.mem (yArea c.cpu).base).bytes) : SignInv (signAt base) := by
  let entry := entered .sign s
  let narrowed := Crypto.BlsFp2SignBit.ARM64.StandardCall.scope (signAt base) entry
  let cpu := signView base s
  have geo := sign_geometry atCall
  have call := entered_effect .sign base s atCall.pc
  have input : Crypto.BlsFp2SignBit.ARM64.StandardCall.inputRegion cpu = yArea c.cpu := geo.input
  have output : Crypto.BlsFp2SignBit.ARM64.StandardCall.outputRegion cpu = signArea c.cpu := geo.output
  have scratch : Crypto.BlsFp2SignBit.ARM64.StandardCall.stackRegion cpu = signWork c.cpu := geo.stack
  have stack := call.stack.trans atCall.stack
  have cpuScope : Crypto.BlsFp2SignBit.ARM64.StandardCall.scope (signAt base) cpu = narrowed := sign_scope_eq base s
  have values := sign_read_values base c.cpu s input call.memory reduced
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
    poolAligned := c.alignedLiteral .signModulus
    childPoolAligned := c.alignedLiteral .signChildModulus
    wrapperValid := c.validCode (.sign .wrapper)
    signValid := c.validCode (.sign (.sign .wrapper))
    canonicalValid := c.validCode (.sign (.sign .canonical))
    multiplyValid := c.validCode (.sign (.sign .multiply))
    poolValid := c.validLiteral .signModulus
    childPoolValid := c.validLiteral .signChildModulus
    stackValid := scratch.symm ▸ local_valid c 896 432 (by decide)
    inputValid := input.symm ▸ local_valid c 1424 96 (by decide)
    outputValid := output.symm ▸ local_valid c 1712 8 (by decide)
    separated := fun p wrote shared => sign_separated c geo p (cpuScope ▸ wrote) (cpuScope ▸ shared)
    stackOutput := ?_
    readInput := ?_
    readPool := fun p held => field_read_view (.inl (.inr (.inr (.inr (.inr (.inl held))))))
      (context.read p (c.readLiteral .signModulus p held))
    readChildPool := fun p held => field_read_view (.inl (.inr (.inr (.inr (.inr (.inr (.inr held)))))))
      (context.read p (c.readLiteral .signChildModulus p held))
    readStack := fun p held => field_read_view (.inr (.inl held))
      (context.read p (c.readFrame p (local_inside c 896 432 (by decide) (show (signWork c.cpu).Contains p from scratch ▸ held))))
    writeStack := fun p held => field_write_view (.inl held)
      (context.write p (c.writeFrame p (local_inside c 896 432 (by decide) (show (signWork c.cpu).Contains p from scratch ▸ held))))
    writeOutput := fun p held => field_write_view (.inr held)
      (context.write p (c.writeFrame p (local_inside c 1712 8 (by decide) (show (signArea c.cpu).Contains p from output ▸ held))))
    lowCanonical := values.1
    highCanonical := values.2
    modulusMatch := (words_at_sign base s (literalArea base .signModulus).base).trans
      ((context.literal_words c .signModulus (by change 48 ≤ 56; decide)).trans
        (c.constants.directModulus .signModulus (by simp)))
    inverseMatch := (word_at_sign base s ((literalArea base .signModulus).base + 48#64)).trans
      ((context.literal_word c .signModulus 48 (by change 56 ≤ 56; decide)).trans
        (c.constants.mulInverse .signModulus (by simp)))
    childModulusMatch := (words_at_sign base s (literalArea base .signChildModulus).base).trans
      ((context.literal_words c .signChildModulus (by change 48 ≤ 56; decide)).trans
        (c.constants.directModulus .signChildModulus (by simp)))
    childInverseMatch := (word_at_sign base s ((literalArea base .signChildModulus).base + 48#64)).trans
      ((context.literal_word c .signChildModulus 48 (by change 56 ≤ 56; decide)).trans
        (c.constants.mulInverse .signChildModulus (by simp)))
    permissions := cpuScope.symm ▸ view_scoped _ _ }
  · dsimp only [cpu]
    rw [signView, view_reg, call.link]
    exact child_return_aligned c .sign
  · change ((signView base s).sp &&& 15#64 == 0#64) = true
    rw [signView, view_sp, stack, working_aligned c]
    rfl
  · rw [input, y_base]
    exact stack_address_aligned c _ (by decide)
  · rw [output, sign_base]
    exact stack_address_aligned c _ (by decide)
  · rw [scratch, output]
    exact local_disjoint c 896 432 1712 8 (by decide) (by decide)
  · intro p held
    have access : narrowed.protected p := .inl (.inr (.inr (.inr (.inr (.inr (.inl held))))))
    rw [input] at held
    exact field_read_view access (context.read p (c.readFrame p (local_inside c 1424 96 (by decide) held)))

#print axioms signInvocation

#print axioms sign_image_base
#print axioms sign_image_size
#print axioms sign_scope_eq

end Crypto.BlsG2Uncompress.ARM64
