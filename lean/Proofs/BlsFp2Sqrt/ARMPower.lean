import Proofs.BlsFp2Sqrt.ARMScalarOperands
import Proofs.BlsFpPow.ARMStandardAuthority
import Proofs.BlsFp12Mul.ARMBorrowView

namespace Crypto.BlsFp2Sqrt.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp2Mul (fieldRegion fieldValue read_field_agree)
open Crypto.HMACSHA256 (frame_base_end regionSlice_inside)
open Crypto.BlsFp12Mul.ARM64
  (view view_reg view_mem view_sp view_scoped code_view restrict_byte_read restrict_byte_write)

noncomputable def powerView (base : Address) (s : State) : State :=
  view (BlsFpPow.ARM64.Standard.scope (powerAt base) s) s

@[simp] theorem power_input (base : Address) (s : State) :
    BlsFpPow.ARM64.Standard.inputArea (powerView base s) = BlsFpPow.ARM64.Standard.inputArea s := rfl
@[simp] theorem power_output (base : Address) (s : State) :
    BlsFpPow.ARM64.Standard.outputArea (powerView base s) = BlsFpPow.ARM64.Standard.outputArea s := rfl
@[simp] theorem power_exponent (base : Address) (s : State) :
    BlsFpPow.ARM64.Standard.exponentArea (powerView base s) = BlsFpPow.ARM64.Standard.exponentArea s := rfl
@[simp] theorem power_stack (base : Address) (s : State) :
    BlsFpPow.ARM64.fullStack (powerView base s) = BlsFpPow.ARM64.fullStack s := rfl
@[simp] theorem power_scope (base : Address) (s : State) :
    BlsFpPow.ARM64.Standard.scope (powerAt base) (powerView base s) = BlsFpPow.ARM64.Standard.scope (powerAt base) s := rfl

theorem power_read_words (base : Address) (s : State) (p : Address) :
    readWords (powerView base s).mem p = readWords s.mem p := by
  simp only [powerView, view_mem, readWords, BlsFp6Mul.RISCV64.restricted_read64]

private theorem slot_aligned {base : Address} (c : Invocation base) {s : State}
    (held : Pointers base c.cpu s) (lane : Fin 4) :
    (slot c.cpu lane).base.toNat % 8 = 0 := by
  have mask := congrArg BitVec.toNat (eq_of_beq (work_aligned c held))
  change s.sp.toNat &&& (2^4 - 1) = 0 at mask
  rw [Nat.and_two_pow_sub_one_eq_mod] at mask
  have aligned : s.sp.toNat % 8 = 0 := by omega
  have address : (slot c.cpu lane).base = s.sp + BitVec.ofNat 64 (48 * lane.val) :=
    (held.address (.work lane)).symm
  rw [address, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),
    Nat.add_mod, aligned, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64)]
  omega

private theorem code_size_fold (chunks : List (Array UInt8)) (prefixBytes : Array UInt8) :
    (chunks.foldl (· ++ ·) prefixBytes).size =
      chunks.foldl (fun acc bytes => acc + bytes.size) prefixBytes.size := by
  induction chunks generalizing prefixBytes with
  | nil => rfl
  | cons first rest ih => simp only [List.foldl_cons, ih, Array.size_append]

private theorem routine_code_size (base : Address) (chunks : List (Array UInt8)) :
    (Crypto.Poly1305.ARM64.routineImage chunks base).code.length =
      chunks.foldl (fun acc bytes => acc + bytes.size) 0 := by
  simp [Crypto.Poly1305.ARM64.routineImage, Crypto.HMACSHA256.ARM64.programAt, code_size_fold]

set_option maxRecDepth 16000 in
private theorem wrapper_code_size (base : Address) :
    (BlsFpPow.ARM64.Standard.imageAt base .wrapper).code.length = 504 :=
  (routine_code_size _ _).trans (by decide +kernel)

set_option maxRecDepth 16000 in
private theorem product_code_size (base : Address) :
    (BlsFpPow.ARM64.Standard.imageAt base .product).code.length = 1824 :=
  (routine_code_size _ _).trans (by decide +kernel)

private theorem power_code {base : Address} {s : State} (c : Invocation base)
    (ctx : Context base c.cpu s) (i : BlsFpPow.ARM64.Standard.Image) :
    (BlsFpPow.ARM64.Standard.imageAt (powerAt base) i).CodeLoaded (powerView base s).mem := by
  cases i with
  | wrapper =>
    have loaded : (BlsFpPow.ARM64.Standard.imageAt (powerAt base) .wrapper).CodeLoaded s.mem := ctx.loaded .power
    refine code_view loaded (fun off fits => .inl (.inl (.inl ?_)))
    rw [wrapper_code_size] at fits
    exact caller_region_contains_offset _ (c.codeValid .power) _ fits
  | product =>
    have loaded : (BlsFpPow.ARM64.Standard.imageAt (powerAt base) .product).CodeLoaded s.mem := by
      rw [← power_image]
      exact ctx.loaded .multiply
    refine code_view loaded (fun off fits => .inl (.inl (.inr ?_)))
    rw [product_code_size] at fits
    have present : (codeArea base .multiply).Contains (nestedMulAt base + BitVec.ofNat 64 off) :=
      caller_region_contains_offset _ (c.codeValid .multiply) _ fits
    change (BlsFpMul.ARM64.StandardCall.imageRegion (BlsFpPow.ARM64.Standard.productBase (powerAt base))).Contains
      (BlsFpPow.ARM64.Standard.productBase (powerAt base) + BitVec.ofNat 64 off)
    rw [power_product]
    exact present

noncomputable def power_invocation {base : Address} (c : Invocation base) {s : State}
    (site : CallSite) (entry : Entered base c.cpu s site) (ctx : Context base c.cpu s)
    (op : site.routine = .power) (normal : site.half = false) (source target : Fin 4)
    (src : site.firstArg = .work source) (dst : site.thirdArg = some (.work target))
    (exponent : site.secondArg = .sqrtExponent) (apart : target ≠ source)
    (canonical : fieldValue s.mem (s.readReg64 .x0) < modulus) :
    BlsFpPow.ARM64.Standard.Invocation (powerAt base) := by
  let v := powerView base s
  have hi : BlsFpPow.ARM64.Standard.inputArea s = slot c.cpu source := by
    change (⟨s.readReg64 .x0, 48⟩ : Region) = _
    rw [entry.arg0, src]
    rfl
  have ho : BlsFpPow.ARM64.Standard.outputArea s = slot c.cpu target := by
    change (⟨s.readReg64 .x2, 48⟩ : Region) = _
    rw [entry.arg2 (.work target) dst]
    rfl
  have he : BlsFpPow.ARM64.Standard.exponentArea s = exponentArea base := by
    change (⟨s.readReg64 .x1, 48⟩ : Region) = _
    rw [entry.arg1 normal, exponent]
    rfl
  have hs : BlsFpPow.ARM64.fullStack s = nestedFrame s 944 := rfl
  have pool : BlsFpPow.ARM64.Standard.poolArea (powerAt base) = modulusArea base := by
    unfold BlsFpPow.ARM64.Standard.poolArea modulusArea
    rw [power_product]
  have available : 944 ≤ v.sp.toNat := by
    have frame : s.sp.toNat + 288 = c.cpu.sp.toNat := by
      rw [entry.pointers.work, work_base]
      exact frame_base_end _ 288 (by have := c.stackAvailable; unfold stackBytes at this; omega)
    change 944 ≤ s.sp.toNat
    have := c.stackAvailable
    unfold stackBytes at this
    omega
  have inner (p : Address) (inside : (BlsFpPow.ARM64.fullStack s).Contains p) :
      (childArea c.cpu).Contains p :=
    nested_frame_inside c entry.pointers 944 (by decide) p (hs ▸ inside)
  have backing (p : Address) (inside : (BlsFpPow.ARM64.fullStack s).Contains p) :
      (frame c.cpu).Contains p :=
    regionSlice_inside _ _ _ (frame_valid c) (by change 0 + 1040 ≤ 1328; decide) p (inner p inside)
  have narrower (p : Address) (owned : (BlsFpPow.ARM64.Standard.scope (powerAt base) s).exclusive p) :
      (scope base c.cpu).exclusive p := by
    rcases owned with output | stack
    · exact .inr (slot_inside c target p (ho ▸ output))
    · exact .inr (backing p stack)
  have readable (p : Address) (inside : (exponentArea base).Contains p) : s.mem.canRead p 1 = true :=
    ctx.read p (c.readConstants p (.inl inside))
  have key : readWords s.mem (oneArea base).base = readWords c.cpu.mem (oneArea base).base := by
    apply read_field_agree _ c.constantsValid.2.2.2.1
    exact fun p hit => ctx.constants p (.inr (.inr (.inr (.inl hit))))
  refine {
    cpu := v
    live := entry.live
    pc := ?_
    wrapperLoaded := power_code c ctx .wrapper
    productLoaded := power_code c ctx .product
    validWrapper := c.codeValid .power
    validProduct := ?_
    validOne := c.constantsValid.2.2.2.1
    validPool := pool.symm ▸ c.constantsValid.2.2.2.2
    validInput := hi.symm ▸ slot_valid c source
    validOutput := ho.symm ▸ slot_valid c target
    validExponent := he.symm ▸ c.constantsValid.1
    validStack := hs.symm ▸ nested_frame_valid c entry.pointers 944 (by decide)
    stackNonwrapping := available
    stackAligned := by change s.spAligned = true; exact work_aligned c entry.pointers
    returnAligned := entry.linkAligned
    inputAligned := hi.symm ▸ slot_aligned c entry.pointers source
    outputAligned := ho.symm ▸ slot_aligned c entry.pointers target
    exponentAligned := he.symm ▸ c.exponentAligned
    outputInput := ho.symm ▸ hi.symm ▸ slots_disjoint c apart
    outputExponent := fun p hit => c.constantsDisjoint p (.inr (slot_inside c target p (ho ▸ hit.1))) (.inl (he ▸ hit.2))
    stackInput := fun p hit => child_slot_disjoint c source p ⟨inner p hit.1, hi ▸ hit.2⟩
    stackOutput := fun p hit => child_slot_disjoint c target p ⟨inner p hit.1, ho ▸ hit.2⟩
    stackExponent := fun p hit => c.constantsDisjoint p (.inr (backing p hit.1)) (.inl (he ▸ hit.2))
    codeDisjoint := ?_
    constantsDisjoint := ?_
    inputRead := ?_
    outputWrite := ?_
    exponentRead := ?_
    stackRead := ?_
    stackWrite := ?_
    oneRead := ?_
    poolRead := ?_
    oneMatch := ?_
    poolMatch := ?_
    inverseMatch := ?_
    canonical := ?_
    permissions := view_scoped _ _ }
  · change s.pc = _
    rw [entry.pc, op]
    rfl
  · unfold BlsFpPow.ARM64.Standard.productArea
    rw [power_product]
    exact c.codeValid .multiply
  · intro p belongs found
    apply c.codeDisjoint p (narrower p belongs)
    rcases found with wrapper | product
    · exact ⟨.power, wrapper⟩
    · exact ⟨.multiply, by simpa only [BlsFpPow.ARM64.Standard.productArea, power_product] using product⟩
  · intro p belongs constant
    apply c.constantsDisjoint p (narrower p belongs)
    rcases constant with one | prime
    · exact .inr (.inr (.inr (.inl one)))
    · exact .inr (.inr (.inr (.inr (.inl (pool ▸ prime)))))
  · intro p belongs
    apply restrict_byte_read
      (sc := BlsFpPow.ARM64.Standard.scope (powerAt base) s)
    · exact .inl (.inr (.inr (.inr belongs)))
    · exact ctx.read p (c.readStack p (slot_inside c source p (hi ▸ belongs)))
  · intro p belongs
    exact restrict_byte_write (.inl belongs) (work_write c ctx target p (ho ▸ belongs))
  · intro p belongs
    exact restrict_byte_read (.inl (.inr (.inr (.inl belongs)))) (readable p (he ▸ belongs))
  · intro p belongs
    exact restrict_byte_read (.inr (.inr belongs)) (ctx.read p (c.readStack p (backing p belongs)))
  · intro p belongs
    exact restrict_byte_write (.inr belongs) (ctx.write p (c.writeStack p (backing p belongs)))
  · intro p belongs
    exact restrict_byte_read (.inl (.inr (.inl (.inl belongs))))
      (ctx.read p (c.readConstants p (.inr (.inr (.inr (.inl belongs))))))
  · intro p belongs
    exact restrict_byte_read (.inl (.inr (.inl (.inr belongs))))
      (ctx.read p (c.readConstants p (.inr (.inr (.inr (.inr (.inl (pool ▸ belongs))))))))
  · change (readWords (powerView base s).mem (oneArea base).base).value = _
    rw [power_read_words, key]
    exact c.oneValue
  · change readWords (powerView base s).mem (BlsFpPow.ARM64.Standard.poolArea (powerAt base)).base = _
    rw [power_read_words, pool]
    exact modulus_value c ctx
  · change (powerView base s).mem.read64 ((BlsFpPow.ARM64.Standard.poolArea (powerAt base)).base + 48#64) = _
    rw [powerView, view_mem, BlsFp6Mul.RISCV64.restricted_read64, pool]
    exact modulus_inverse c ctx
  · change (readWords (powerView base s).mem (s.readReg64 .x0)).value < _
    rw [power_read_words]
    exact canonical

end Crypto.BlsFp2Sqrt.ARM64
