import Proofs.BlsFpInverse.ARMStandardPowerAvailable
import Proofs.BlsFpPow.ARMStandardWholePublic
import Proofs.BlsFp12Mul.ARMViewReplay

namespace Crypto.BlsFpInverse.ARM64.Standard

open Crypto.BlsFpInverse.Standard

set_option maxRecDepth 18000
set_option maxHeartbeats 3500000

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp12Mul.ARM64 (view view_mem view_sp view_reg view_pc view_live view_scoped)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restrictPerm restricted_read8 restricted_read64 restricted_read restricted_write restricted_exec)
open Crypto.BlsFpPow.ARM64.Standard (wrapperArea productArea)
open Classical

private theorem child_input {base : Address} (c : Invocation base) :
    Crypto.BlsFpPow.ARM64.Standard.inputArea (poweredEntry c.cpu) = inputArea c.cpu := by
  unfold Crypto.BlsFpPow.ARM64.Standard.inputArea
  rw [(power_entry c.cpu c.pc).input]
  rfl

theorem child_output {base : Address} (c : Invocation base) :
    Crypto.BlsFpPow.ARM64.Standard.outputArea (poweredEntry c.cpu) = outputArea c.cpu := by
  unfold Crypto.BlsFpPow.ARM64.Standard.outputArea
  rw [(power_entry c.cpu c.pc).output]
  rfl

private theorem child_exponent {base : Address} (c : Invocation base) :
    Crypto.BlsFpPow.ARM64.Standard.exponentArea (poweredEntry c.cpu) = exponentArea base := by
  unfold Crypto.BlsFpPow.ARM64.Standard.exponentArea exponentArea
  rw [(power_entry c.cpu c.pc).exponent]

private theorem child_pool (base : Address) : Crypto.BlsFpPow.ARM64.Standard.poolArea (powAt base) = modulusArea base := by
  unfold Crypto.BlsFpPow.ARM64.Standard.poolArea modulusArea
  rw [nested_product_address]

private theorem child_code (base : Address) (p : Address) :
    Crypto.BlsFpPow.ARM64.Standard.codeMember (powAt base) p → codeMember base p := by
  intro found
  rcases found with power | multiply
  · exact ⟨.power, power⟩
  · refine ⟨.multiply, ?_⟩
    simpa only [Crypto.BlsFpPow.ARM64.Standard.productArea, nested_product_address] using multiply

private theorem child_exclusive {base : Address} (c : Invocation base) (p : Address)
    (owns : (Crypto.BlsFpPow.ARM64.Standard.scope (powAt base) (poweredEntry c.cpu)).exclusive p) :
    (scope base c.cpu).exclusive p := by
  change (Crypto.BlsFpPow.ARM64.Standard.outputArea (poweredEntry c.cpu)).Contains p ∨
    (Crypto.BlsFpPow.ARM64.fullStack (poweredEntry c.cpu)).Contains p at owns
  rw [child_output c, child_frame c] at owns
  exact owns.elim Or.inl (fun h => .inr (child_inside c h))

private theorem child_live_stack {base : Address} (c : Invocation base) :
    (poweredEntry c.cpu).spAligned = true := by
  have top := aligned_candidate c
  change (((poweredEntry c.cpu).sp &&& 15#64) == 0#64) = true
  rw [(power_entry c.cpu c.pc).stack]
  apply beq_iff_eq.mpr
  apply BitVec.eq_of_toNat_eq
  change (c.cpu.sp - 96#64).toNat &&& (2 ^ 4 - 1) = 0
  rwa [Nat.and_two_pow_sub_one_eq_mod]

def powerScope (base : Address) (s : State) : BorrowScope :=
  Crypto.BlsFpPow.ARM64.Standard.scope (powAt base) (poweredEntry s)

noncomputable def narrowedPower (base : Address) (s : State) : State :=
  view (powerScope base s) (poweredEntry s)

private theorem view_input_area (sc : BorrowScope) (s : State) :
    Crypto.BlsFpPow.ARM64.Standard.inputArea (view sc s) = Crypto.BlsFpPow.ARM64.Standard.inputArea s :=
  congrArg (fun p : Address => (⟨p, 48⟩ : Region)) (view_reg sc s .x0)

private theorem view_output_area (sc : BorrowScope) (s : State) :
    Crypto.BlsFpPow.ARM64.Standard.outputArea (view sc s) = Crypto.BlsFpPow.ARM64.Standard.outputArea s :=
  congrArg (fun p : Address => (⟨p, 48⟩ : Region)) (view_reg sc s .x2)

private theorem view_exponent_area (sc : BorrowScope) (s : State) :
    Crypto.BlsFpPow.ARM64.Standard.exponentArea (view sc s) = Crypto.BlsFpPow.ARM64.Standard.exponentArea s :=
  congrArg (fun p : Address => (⟨p, 48⟩ : Region)) (view_reg sc s .x1)

private theorem view_full_stack (sc : BorrowScope) (s : State) :
    Crypto.BlsFpPow.ARM64.fullStack (view sc s) = Crypto.BlsFpPow.ARM64.fullStack s :=
  congrArg (fun p : Address => (⟨p - 944#64, Crypto.BlsFpPow.ARM64.stackBytes⟩ : Region)) (view_sp sc s)

private theorem narrow_input (base : Address) (s : State) :
    Crypto.BlsFpPow.ARM64.Standard.inputArea (narrowedPower base s) =
      Crypto.BlsFpPow.ARM64.Standard.inputArea (poweredEntry s) := view_input_area _ _

private theorem narrow_output (base : Address) (s : State) :
    Crypto.BlsFpPow.ARM64.Standard.outputArea (narrowedPower base s) =
      Crypto.BlsFpPow.ARM64.Standard.outputArea (poweredEntry s) := view_output_area _ _

private theorem narrow_exponent (base : Address) (s : State) :
    Crypto.BlsFpPow.ARM64.Standard.exponentArea (narrowedPower base s) =
      Crypto.BlsFpPow.ARM64.Standard.exponentArea (poweredEntry s) := view_exponent_area _ _

private theorem narrow_stack (base : Address) (s : State) :
    Crypto.BlsFpPow.ARM64.fullStack (narrowedPower base s) =
      Crypto.BlsFpPow.ARM64.fullStack (poweredEntry s) := view_full_stack _ _

theorem narrow_sp (base : Address) (s : State) :
    (narrowedPower base s).sp = (poweredEntry s).sp := view_sp _ _

theorem narrow_reg (base : Address) (s : State) (r : Reg) :
    (narrowedPower base s).readReg64 r = (poweredEntry s).readReg64 r := view_reg _ _ _

private theorem narrow_mem (base : Address) (s : State) :
    (narrowedPower base s).mem = restrictMem (powerScope base s) (poweredEntry s).mem := view_mem _ _

private theorem mask_word (sc : BorrowScope) (m : Arm64.Memory) (p : Address) :
    readWords (restrictMem sc m) p = readWords m p := by simp only [readWords, restricted_read64]

private theorem mask_read (sc : BorrowScope) (m : Arm64.Memory) (p : Address) (inside : sc.protected p) :
    (restrictMem sc m).canRead p 1 = m.canRead p 1 := by
  apply restricted_read
  intro i h
  have only : i = 0 := by omega
  subst i
  simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using inside

private theorem mask_write (sc : BorrowScope) (m : Arm64.Memory) (p : Address) (inside : sc.exclusive p) :
    (restrictMem sc m).canWrite p 1 = m.canWrite p 1 := by
  apply restricted_write
  intro i h
  have only : i = 0 := by omega
  subst i
  simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using inside

theorem projected_word (base : Address) (s : State) (p : Address) :
    readWords (narrowedPower base s).mem p = readWords (poweredEntry s).mem p := mask_word _ _ _

private theorem mask_rx_cell (sc : BorrowScope) (m : Arm64.Memory) (p : Address) (held : sc.protected p)
    (rx : m.perm p = some Perm.rx) : (restrictMem sc m).cells p = m.cells p := by
  cases cell : m.cells p with
  | none => simp [Arm64.Memory.perm, cell] at rx
  | some pair =>
    obtain ⟨raw, byte⟩ := pair
    cases raw with
    | none => simp [Arm64.Memory.perm, cell] at rx
    | some flags =>
      have noWrite : flags.w = false := by
        have eq : flags.rwx = Perm.rx := by simpa only [Arm64.Memory.perm, cell, Option.some.injEq] using rx
        exact congrArg Perm.w eq
      obtain ⟨r, w, x, lazy, anon⟩ := flags
      change w = false at noWrite
      subst w
      simp [restrictMem, restrictPerm, cell, held]

private theorem narrow_code {sc : BorrowScope} {prog : Program} {m : Arm64.Memory}
    (image : prog.CodeLoaded m)
    (held : ∀ i < prog.code.length, sc.protected (prog.base + BitVec.ofNat 64 i)) :
    prog.CodeLoaded (restrictMem sc m) := by
  obtain ⟨aligned, valid, bytes⟩ := codeLoaded_iff.mp image
  apply codeLoaded_iff.mpr
  refine ⟨aligned, valid, ?_⟩
  intro i hi
  have old := bytes i hi
  have same := mask_rx_cell sc m _ (held i hi) old.2.1
  refine ⟨(restricted_read8 _ _ _).trans old.1, ?_, ?_⟩
  · simpa only [Arm64.Memory.perm, same] using old.2.1
  · simpa only [Arm64.Memory.isLazyFree, same] using old.2.2

private theorem code_held {base : Address} (c : Invocation base) (i : Crypto.BlsFpPow.ARM64.Standard.Image)
    (j : Nat) (bound : j < (Crypto.BlsFpPow.ARM64.Standard.imageAt (powAt base) i).code.length) :
    (powerScope base c.cpu).protected
      ((Crypto.BlsFpPow.ARM64.Standard.imageAt (powAt base) i).base + BitVec.ofNat 64 j) := by
  cases i
  · refine .inl (.inl (.inl (caller_region_contains_offset (wrapperArea (powAt base)) (c.codeValid .power) j ?_)))
    exact bound
  · have valid : (productArea (powAt base)).Valid := by
      simpa only [productArea, nested_product_address] using c.codeValid .multiply
    refine .inl (.inl (.inr (caller_region_contains_offset (productArea (powAt base)) valid j ?_)))
    exact bound

private theorem projected_input_aligned {base : Address} (c : Invocation base) :
    (Crypto.BlsFpPow.ARM64.Standard.inputArea (narrowedPower base c.cpu)).base.toNat % 8 = 0 :=
  (congrArg (fun r : Region => r.base.toNat % 8) ((narrow_input base c.cpu).trans (child_input c))).trans
    c.inputAligned

private theorem projected_output_aligned {base : Address} (c : Invocation base) :
    (Crypto.BlsFpPow.ARM64.Standard.outputArea (narrowedPower base c.cpu)).base.toNat % 8 = 0 :=
  (congrArg (fun r : Region => r.base.toNat % 8) ((narrow_output base c.cpu).trans (child_output c))).trans
    c.outputAligned

private theorem projected_exponent_aligned {base : Address} (c : Invocation base) :
    (Crypto.BlsFpPow.ARM64.Standard.exponentArea (narrowedPower base c.cpu)).base.toNat % 8 = 0 :=
  (congrArg (fun r : Region => r.base.toNat % 8) ((narrow_exponent base c.cpu).trans (child_exponent c))).trans
    c.exponentAligned

private theorem transport_disjoint {a b x y : Region} (left : a = x) (right : b = y)
    (outside : x.Disjoint y) : a.Disjoint b := by
  cases left
  cases right
  exact outside

theorem projected_input_area {base : Address} (c : Invocation base) :
    Crypto.BlsFpPow.ARM64.Standard.inputArea (narrowedPower base c.cpu) = inputArea c.cpu :=
  (narrow_input base c.cpu).trans (child_input c)

theorem projected_output_area {base : Address} (c : Invocation base) :
    Crypto.BlsFpPow.ARM64.Standard.outputArea (narrowedPower base c.cpu) = outputArea c.cpu :=
  (narrow_output base c.cpu).trans (child_output c)

theorem projected_exponent_area {base : Address} (c : Invocation base) :
    Crypto.BlsFpPow.ARM64.Standard.exponentArea (narrowedPower base c.cpu) = exponentArea base :=
  (narrow_exponent base c.cpu).trans (child_exponent c)

private theorem projected_stack_area {base : Address} (c : Invocation base) :
    Crypto.BlsFpPow.ARM64.fullStack (narrowedPower base c.cpu) = childFrame c.cpu :=
  (narrow_stack base c.cpu).trans (child_frame c)

private theorem output_no_exponent {base : Address} (c : Invocation base) :
    (outputArea c.cpu).Disjoint (exponentArea base) :=
  fun p hit => c.constantsDisjoint p (.inl hit.1) (.inl hit.2)

private theorem child_no_exponent {base : Address} (c : Invocation base) :
    (childFrame c.cpu).Disjoint (exponentArea base) :=
  fun p hit => c.constantsDisjoint p (.inr (child_inside c hit.1)) (.inl hit.2)

private theorem projected_exclusive {base : Address} (c : Invocation base) (p : Address)
    (held : (Crypto.BlsFpPow.ARM64.Standard.scope (powAt base) (narrowedPower base c.cpu)).exclusive p) :
    (powerScope base c.cpu).exclusive p :=
  held.elim (fun h => .inl (narrow_output base c.cpu ▸ h)) (fun h => .inr (narrow_stack base c.cpu ▸ h))

private theorem narrow_read {base : Address} (c : Invocation base) (p : Address)
    (held : (powerScope base c.cpu).protected p) (grant : (poweredEntry c.cpu).mem.canRead p 1 = true) :
    (narrowedPower base c.cpu).mem.canRead p 1 = true :=
  ((congrArg (fun m : Arm64.Memory => m.canRead p 1) (narrow_mem base c.cpu)).trans
    (mask_read (powerScope base c.cpu) (poweredEntry c.cpu).mem p held)).trans grant

private theorem narrow_write {base : Address} (c : Invocation base) (p : Address)
    (held : (powerScope base c.cpu).exclusive p) (grant : (poweredEntry c.cpu).mem.canWrite p 1 = true) :
    (narrowedPower base c.cpu).mem.canWrite p 1 = true :=
  ((congrArg (fun m : Arm64.Memory => m.canWrite p 1) (narrow_mem base c.cpu)).trans
    (mask_write (powerScope base c.cpu) (poweredEntry c.cpu).mem p held)).trans grant

private theorem mask_input_grant {base : Address} (c : Invocation base) (p : Address)
    (hit : (Crypto.BlsFpPow.ARM64.Standard.inputArea (narrowedPower base c.cpu)).Contains p) :
    (narrowedPower base c.cpu).mem.canRead p 1 = true := by
  have original : (Crypto.BlsFpPow.ARM64.Standard.inputArea (poweredEntry c.cpu)).Contains p := narrow_input base c.cpu ▸ hit
  have reads : (inputArea c.cpu).Contains p := projected_input_area c ▸ hit
  have no : ¬(Crypto.BlsFpPow.ARM64.Standard.outputArea (poweredEntry c.cpu)).Contains p := fun put =>
    c.disjoint p ⟨child_output c ▸ put, reads⟩
  exact narrow_read c p (.inl (.inr (.inr (.inr original))))
    (frame_read c p (c.readInput p reads))

private theorem projected_stack_available {base : Address} (c : Invocation base) :
    944 ≤ (narrowedPower base c.cpu).sp.toNat := by
  rw [narrow_sp, (power_entry c.cpu c.pc).stack]
  exact child_stack_available c

private theorem projected_return_aligned {base : Address} (c : Invocation base) :
    ((narrowedPower base c.cpu).readReg64 .lr).toNat % 4 = 0 := by
  rw [narrow_reg, (power_entry c.cpu c.pc).link, BitVec.toNat_add,
    Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2 ^ 64), Nat.add_mod, c.alignedPC]
  rfl

private theorem projected_live {base : Address} (c : Invocation base) :
    (narrowedPower base c.cpu).status = .Running :=
  (view_live (powerScope base c.cpu) (poweredEntry c.cpu)).trans (power_entry_running c)

private theorem projected_pc {base : Address} (c : Invocation base) :
    (narrowedPower base c.cpu).pc = powAt base :=
  (view_pc (powerScope base c.cpu) (poweredEntry c.cpu)).trans (power_entry c.cpu c.pc).pc

private theorem projected_aligned {base : Address} (c : Invocation base) :
    (narrowedPower base c.cpu).spAligned = true :=
  (congrArg (fun p : Address => (p &&& 15#64) == 0#64) (narrow_sp base c.cpu)).trans (child_live_stack c)

private theorem view_scope (base : Address) (sc : BorrowScope) (s : State) :
    Crypto.BlsFpPow.ARM64.Standard.scope base (view sc s) = Crypto.BlsFpPow.ARM64.Standard.scope base s := by
  unfold Crypto.BlsFpPow.ARM64.Standard.scope
  rw [view_input_area, view_output_area, view_exponent_area, view_full_stack]

private theorem projected_permissions {base : Address} (c : Invocation base) :
    ScopedPermissions (Crypto.BlsFpPow.ARM64.Standard.scope (powAt base) (narrowedPower base c.cpu))
      (narrowedPower base c.cpu).mem := by
  have child := view_scoped (powerScope base c.cpu) (poweredEntry c.cpu).mem
  have eq := view_scope (powAt base) (powerScope base c.cpu) (poweredEntry c.cpu)
  change ScopedPermissions (Crypto.BlsFpPow.ARM64.Standard.scope (powAt base)
    (view (powerScope base c.cpu) (poweredEntry c.cpu))) (narrowedPower base c.cpu).mem
  rw [eq, narrow_mem]
  exact child

/-- Invoke the child with the permission view of its own output, stack and read regions. -/
noncomputable def powerInvocation {base : Address} (c : Invocation base) {trace : List InstructionObservation}
    (front : LinkedExecution (imageAt base) c.cpu trace (poweredEntry c.cpu)) :
    Crypto.BlsFpPow.ARM64.Standard.Invocation (powAt base) := by
  refine {
    cpu := narrowedPower base c.cpu
    live := projected_live c
    pc := projected_pc c
    wrapperLoaded := ?_
    productLoaded := ?_
    validWrapper := c.codeValid .power
    validProduct := ?_
    validOne := c.oneValid
    validPool := ?_
    validInput := (projected_input_area c).symm ▸ c.inputValid
    validOutput := (projected_output_area c).symm ▸ c.outputValid
    validExponent := (projected_exponent_area c).symm ▸ c.exponentValid
    validStack := (projected_stack_area c).symm ▸ (stack_subset c 0 944 (by decide)).1
    stackNonwrapping := projected_stack_available c
    stackAligned := projected_aligned c
    returnAligned := projected_return_aligned c
    inputAligned := projected_input_aligned c
    outputAligned := projected_output_aligned c
    exponentAligned := projected_exponent_aligned c
    outputInput := transport_disjoint (projected_output_area c) (projected_input_area c) c.disjoint
    outputExponent := transport_disjoint (projected_output_area c) (projected_exponent_area c) (output_no_exponent c)
    stackInput := transport_disjoint (projected_stack_area c) (projected_input_area c) (child_no_input c)
    stackOutput := transport_disjoint (projected_stack_area c) (projected_output_area c) (child_no_output c)
    stackExponent := transport_disjoint (projected_stack_area c) (projected_exponent_area c) (child_no_exponent c)
    codeDisjoint := fun p owned code => c.codeDisjoint p
      (child_exclusive c p (projected_exclusive c p owned)) (child_code base p code)
    constantsDisjoint := ?_
    inputRead := mask_input_grant c
    outputWrite := fun p hit => narrow_write c p (.inl (narrow_output base c.cpu ▸ hit))
      ((frame_write c p 1).trans (c.writeOutput p (projected_output_area c ▸ hit)))
    exponentRead := fun p hit => narrow_read c p (.inl (.inr (.inr (.inl (narrow_exponent base c.cpu ▸ hit)))))
      (frame_read c p (c.readConstants p (.inl (projected_exponent_area c ▸ hit))))
    stackRead := fun p hit => narrow_read c p (.inr (.inr (narrow_stack base c.cpu ▸ hit)))
      (frame_read c p (c.readStack p (child_inside c (projected_stack_area c ▸ hit))))
    stackWrite := fun p hit => narrow_write c p (.inr (narrow_stack base c.cpu ▸ hit))
      ((frame_write c p 1).trans (c.writeStack p (child_inside c (projected_stack_area c ▸ hit))))
    oneRead := fun p hit => narrow_read c p (.inl (.inr (.inl (.inl hit))))
      (frame_read c p (c.readConstants p (.inr (.inl hit))))
    poolRead := fun p hit => narrow_read c p (.inl (.inr (.inl (.inr hit))))
      (frame_read c p (c.readConstants p (.inr (.inr (child_pool base ▸ hit)))))
    oneMatch := ?_
    poolMatch := ?_
    inverseMatch := ?_
    canonical := ?_
    permissions := projected_permissions c }
  · rw [narrow_mem]
    exact narrow_code (front.keeps_code (c.loaded .power)) (code_held c .wrapper)
  · rw [narrow_mem]
    apply narrow_code _ (code_held c .product)
    have image := front.keeps_code (c.loaded .multiply)
    simpa only [Crypto.BlsFpPow.ARM64.Standard.imageAt, nested_product_address] using image
  · simpa only [Crypto.BlsFpPow.ARM64.Standard.productArea, nested_product_address] using c.codeValid .multiply
  · rw [child_pool]; exact c.modulusValid
  · intro p owned constant
    apply c.constantsDisjoint p (child_exclusive c p (projected_exclusive c p owned))
    rcases constant with one | pool
    · exact .inr (.inl one)
    · exact .inr (.inr (child_pool base ▸ pool))
  · change (readWords (narrowedPower base c.cpu).mem (oneArea base).base).value = _
    rw [projected_word, saved_one c]
    exact c.oneValue
  · rw [child_pool]
    change readWords (narrowedPower base c.cpu).mem (modulusArea base).base = _
    rw [projected_word, saved_modulus c]
    exact c.modulusValue
  · rw [child_pool]
    change (restrictMem (powerScope base c.cpu) (poweredEntry c.cpu).mem).read64 _ = _
    rw [restricted_read64, saved_inverse c]
    exact c.inverseValue
  · rw [projected_input_area c]
    change (readWords (narrowedPower base c.cpu).mem (inputArea c.cpu).base).value < _
    rw [projected_word, saved_input c]
    exact c.inputReduced

theorem power_invocation_cpu {base : Address} (c : Invocation base) {trace : List InstructionObservation}
    (path : LinkedExecution (imageAt base) c.cpu trace (poweredEntry c.cpu)) :
    (powerInvocation c path).cpu = narrowedPower base c.cpu := rfl

end Crypto.BlsFpInverse.ARM64.Standard
