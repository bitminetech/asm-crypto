import Proofs.BlsG1Uncompress.ARMLocalMemory
import Proofs.BlsG1Uncompress.ARMMulGeometry

namespace Crypto.BlsG1Uncompress.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFp12Mul.ARM64 (view view_scoped view_mem)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)
open Crypto.BlsG2Compress.ARM64 (field_code_view field_read_view field_write_view field_words_view)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256 (frame_base_end)

local notation "RootInv" => Crypto.BlsFpSqrt.ARM64.Standard.Invocation
local notation "rootScope" => Crypto.BlsFpSqrt.ARM64.Standard.scope
local notation "rootInput" => Crypto.BlsFpSqrt.ARM64.Standard.inputArea
local notation "rootOutput" => Crypto.BlsFpSqrt.ARM64.Standard.outputArea
local notation "rootFrame" => Crypto.BlsFpSqrt.ARM64.Standard.frame

noncomputable def rootView (base : Address) (entry : State) : State :=
  view (rootScope (sqrtAt base) entry) entry

private theorem root_scope_view (base : Address) (entry : State) :
    rootScope (sqrtAt base) (rootView base entry) = rootScope (sqrtAt base) entry := rfl

private theorem folded_size (chunks : List (Array UInt8)) (initial : Array UInt8) :
    (chunks.foldl (· ++ ·) initial).size = chunks.foldl (fun n bytes => n + bytes.size) initial.size := by
  induction chunks generalizing initial with
  | nil => rfl
  | cons first rest ih => simp only [List.foldl_cons, ih, Array.size_append]

private theorem routine_size (base : Address) (chunks : List (Array UInt8)) :
    (Crypto.Poly1305.ARM64.routineImage chunks base).code.length =
      chunks.foldl (fun n bytes => n + bytes.size) 0 := by
  simp [Crypto.Poly1305.ARM64.routineImage, Crypto.HMACSHA256.ARM64.programAt, folded_size]

set_option maxRecDepth 15000 in
private theorem root_image_size (base : Address) (part : Crypto.BlsFpSqrt.ARM64.Standard.Image) :
    (imageAt base (.sqrt part)).code.length = (codeArea base (.sqrt part)).bytes := by
  cases part
  · exact (routine_size _ _).trans (by change _ = 268; decide +kernel)
  · exact (routine_size _ _).trans (by change _ = 504; decide +kernel)
  · exact (routine_size _ _).trans (by change _ = 1824; decide +kernel)

private theorem root_image_base (base : Address) (part : Crypto.BlsFpSqrt.ARM64.Standard.Image) :
    (imageAt base (.sqrt part)).base = (codeArea base (.sqrt part)).base := by cases part <;> rfl

private theorem root_code_loaded {base : Address} (c : Invocation base) {entry : State}
    (ctx : Context base c.cpu entry) (part : Crypto.BlsFpSqrt.ARM64.Standard.Image) :
    (imageAt base (.sqrt part)).CodeLoaded (rootView base entry).mem := by
  apply field_code_view (ctx.loaded (.sqrt part))
  intro idx bounded
  rw [root_image_base]
  exact .inl (.inl ⟨part, caller_region_contains_offset _ (c.validCode (.sqrt part)) idx
    (root_image_size base part ▸ bounded)⟩)

private theorem local_alignment {base : Address} (c : Invocation base) (n : Address)
    (aligned : n.toNat % 4 = 0) : (base + n).toNat % 4 = 0 := by
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2^64), Nat.add_mod, c.alignedPC, aligned]

private theorem root_align_y {base : Address} (c : Invocation base) : (yArea c.cpu).base.toNat % 8 = 0 := by
  have bits := congrArg BitVec.toNat (working_aligned c)
  change (workingStack c.cpu).toNat &&& (2^4 - 1) = 0 at bits
  rw [Nat.and_two_pow_sub_one_eq_mod] at bits
  rw [y_base, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64)]
  change ((workingStack c.cpu).toNat + 48) % 8 = 0
  omega

private theorem root_const_inside (base p : Address) (held : Crypto.BlsFpSqrt.ARM64.Standard.constantsMember (sqrtAt base) p) :
    literalMember base p :=
  held.elim (fun member => ⟨.rootExponent, member⟩) (fun h => h.elim
    (fun member => ⟨.rootOne, member⟩) (fun member => ⟨.rootModulus, member⟩))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4400000 in
noncomputable def rootInvocationAt {base : Address} (c : Invocation base) (entry : State)
    (geo : SqrtGeometry c.cpu entry) (ctx : Context base c.cpu entry)
    (running : entry.status = .Running) (entryPC : entry.pc = sqrtAt base)
    (entrySP : entry.sp = workingStack c.cpu)
    (returnPC : entry.readReg64 .lr = base + BitVec.ofNat 64 (CallSite.sqrt.offset + 4))
    (canonical : (readWords entry.mem (rhsArea c.cpu).base).value < modulus) : RootInv (sqrtAt base) := by
  let sm := rootView base entry
  have src : rootInput sm = rhsArea c.cpu := geo.source
  have dst : rootOutput sm = yArea c.cpu := geo.destination
  have stk : rootFrame sm = sqrtFrame c.cpu := geo.stack
  have iApart : (rootOutput sm).Disjoint (rootInput sm) := by
    rw [dst, src]
    exact local_disjoint c 1184 48 1280 48 (by decide) (by decide)
  have inputLocal (p : Address) (h : (rootInput sm).Contains p) : (frame c.cpu).Contains p := by
    rw [src] at h
    exact local_inside c 1280 48 (by decide) h
  have outputLocal (p : Address) (h : (rootOutput sm).Contains p) : (frame c.cpu).Contains p := by
    rw [dst] at h
    exact local_inside c 1184 48 (by decide) h
  have stackLocal (p : Address) (h : (rootFrame sm).Contains p) : (frame c.cpu).Contains p := by
    rw [stk] at h
    exact local_inside c 0 1136 (by decide) h
  have writeLocal (p : Address) (h : (rootScope (sqrtAt base) sm).exclusive p) :
      (frame c.cpu).Contains p := h.elim (outputLocal p) (stackLocal p)
  have spNat := frame_base_end c.cpu.sp 304 (by have room := c.stackAvailable; omega)
  have permissions := view_scoped (rootScope (sqrtAt base) entry) entry.mem
  refine {
    cpu := sm
    active := running
    pc := entryPC
    alignedPC := local_alignment c _ (by decide)
    alignedSP := ?_
    returnAligned := ?_
    inputAligned := by rw [src]; exact rhs_aligned c
    outputAligned := by rw [dst]; exact root_align_y c
    exponentAligned := c.alignedLiteral .rootExponent
    stackAvailable := ?_
    inputValid := src.symm ▸ local_valid c 1280 48 (by decide)
    outputValid := dst.symm ▸ local_valid c 1184 48 (by decide)
    stackValid := stk.symm ▸ local_valid c 0 1136 (by decide)
    codeValid := fun part => c.validCode (.sqrt part)
    exponentValid := c.validLiteral .rootExponent
    oneValid := c.validLiteral .rootOne
    modulusValid := c.validLiteral .rootModulus
    outputInput := iApart
    stackInput := by rw [stk, src]; exact local_disjoint c 0 1136 1280 48 (by decide) (by decide)
    stackOutput := by rw [stk, dst]; exact local_disjoint c 0 1136 1184 48 (by decide) (by decide)
    codeDisjoint := fun p write ⟨part, code⟩ =>
      c.separated p (.inr (writeLocal p write)) (.inr (.inl ⟨.sqrt part, code⟩))
    constantsDisjoint := fun p write const =>
      c.separated p (.inr (writeLocal p write)) (.inr (.inr (root_const_inside _ _ const)))
    loaded := root_code_loaded c ctx
    permissions := (root_scope_view base entry).symm ▸ permissions
    readInput := ?_
    writeOutput := ?_
    readStack := ?_
    writeStack := ?_
    readConstants := ?_
    inputReduced := ?_
    exponentValue := ?_
    oneValue := ?_
    modulusValue := ?_
    inverseValue := ?_ }
  · change (entry.sp &&& 15#64 == 0#64) = true
    rw [entrySP, working_aligned c]
    rfl
  · change (entry.readReg64 .lr).toNat % 4 = 0
    rw [returnPC]
    exact local_alignment c _ (by decide)
  · change 1136 ≤ entry.sp.toNat
    rw [entrySP]
    have room := c.stackAvailable
    change (workingStack c.cpu).toNat + 304 = c.cpu.sp.toNat at spNat
    omega
  · intro p held
    exact field_read_view (.inl (.inr (.inr ⟨held, fun hit => iApart p ⟨hit, held⟩⟩)))
      (ctx.read p (c.readFrame p (inputLocal p held)))
  · intro p held
    exact field_write_view (.inl held) (ctx.write p (c.writeFrame p (outputLocal p held)))
  · intro p held
    exact field_read_view (.inr (.inr held)) (ctx.read p (c.readFrame p (stackLocal p held)))
  · intro p held
    exact field_write_view (.inr held) (ctx.write p (c.writeFrame p (stackLocal p held)))
  · intro p held
    obtain ⟨kind, contained⟩ := root_const_inside base p held
    exact field_read_view (.inl (.inr (.inl held))) (ctx.read p (c.readLiteral kind p contained))
  · change (readWords (rootView base entry).mem (rootInput sm).base).value < modulus
    rw [src, rootView, view_mem, field_words_view]
    exact canonical
  · change (readWords (rootView base entry).mem (literalArea base .rootExponent).base).value = _
    rw [rootView, view_mem, field_words_view, ctx.literal_words c .rootExponent (Nat.le_refl 48)]
    exact c.constants.exponent
  · change (readWords (rootView base entry).mem (literalArea base .rootOne).base).value = _
    rw [rootView, view_mem, field_words_view, ctx.literal_words c .rootOne (Nat.le_refl 48)]
    exact c.constants.rootOne
  · change readWords (rootView base entry).mem (literalArea base .rootModulus).base = _
    rw [rootView, view_mem, field_words_view, ctx.literal_words c .rootModulus (by change 48 ≤ 56; decide)]
    exact c.constants.directModulus .rootModulus (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  · change (rootView base entry).mem.read64 ((literalArea base .rootModulus).base + 48#64) = _
    rw [rootView, view_mem, restricted_read64, ctx.literal_word c .rootModulus 48 (by change 56 ≤ 56; decide)]
    exact c.constants.mulInverse .rootModulus (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))

end Crypto.BlsG1Uncompress.ARM64
