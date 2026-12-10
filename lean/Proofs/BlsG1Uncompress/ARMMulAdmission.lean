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

local notation "MulInvocation" => Crypto.BlsFpMul.ARM64.StandardCall.Invocation
local notation "mulScope" => Crypto.BlsFpMul.ARM64.StandardCall.mulScope
local notation "field" => Crypto.BlsFpMul.ARM64.StandardCall.fieldRegion
local notation "mulFrame" => Crypto.BlsFpMul.ARM64.StandardCall.stackRegion
local notation "mulConstants" => Crypto.BlsFpMul.ARM64.StandardCall.modulusRegion
local notation "mulCode" => Crypto.BlsFpMul.ARM64.StandardCall.imageRegion

noncomputable def productView (base : Address) (entry : State) : State :=
  view (mulScope (mulAt base) entry) entry

private theorem product_scope_view (base : Address) (entry : State) :
    mulScope (mulAt base) (productView base entry) = mulScope (mulAt base) entry := rfl

private theorem folded_size (chunks : List (Array UInt8)) (initial : Array UInt8) :
    (chunks.foldl (· ++ ·) initial).size = chunks.foldl (fun n bytes => n + bytes.size) initial.size := by
  induction chunks generalizing initial with
  | nil => rfl
  | cons first rest ih => simp only [List.foldl_cons, ih, Array.size_append]

set_option maxRecDepth 15000 in
private theorem mul_image_size (base : Address) : (imageAt base .multiply).code.length = 1824 := by
  have extent {addr : Address} (chunks : List (Array UInt8)) :
      (Crypto.Poly1305.ARM64.routineImage chunks addr).code.length =
        chunks.foldl (fun n bytes => n + bytes.size) 0 := by
    simp [Crypto.Poly1305.ARM64.routineImage, Crypto.HMACSHA256.ARM64.programAt, folded_size]
  exact (extent _).trans (by change _ = 1824; decide +kernel)

private theorem mul_loaded {base : Address} (c : Invocation base) {entry : State}
    (ctx : Context base c.cpu entry) : (imageAt base .multiply).CodeLoaded (productView base entry).mem := by
  apply field_code_view (ctx.loaded .multiply)
  intro off within
  have member := caller_region_contains_offset (codeArea base .multiply) (c.validCode .multiply) off
    (by change off < 1824; rwa [← mul_image_size base])
  exact .inl (.inl member)

private theorem field_read_protected {base : Address} (entry : State) {p : Address}
    (input : (field (entry.readReg64 .x0)).Contains p ∨ (field (entry.readReg64 .x1)).Contains p) :
    (mulScope (mulAt base) entry).protected p := by
  by_cases overlap : (field (entry.readReg64 .x2)).Contains p
  · exact .inr (.inl overlap)
  · exact .inl (.inr (.inr ⟨input, overlap⟩))

private theorem product_link_aligned {base : Address} (c : Invocation base) (site : ProductSite) :
    (base + BitVec.ofNat 64 (site.call.offset + 4)).toNat % 4 = 0 := by
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2 ^ 64), Nat.add_mod, c.alignedPC]
  cases site <;> decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4800000 in
noncomputable def productInvocationAt {base : Address} (site : ProductSite) (c : Invocation base) (entry : State)
    (geo : ProductGeometry site c.cpu entry) (ctx : Context base c.cpu entry)
    (live : entry.status = .Running) (pc : entry.pc = mulAt base) (sp : entry.sp = workingStack c.cpu)
    (link : entry.readReg64 .lr = base + BitVec.ofNat 64 (site.call.offset + 4))
    (canonical : (readWords entry.mem (xArea c.cpu).base).value < modulus) :
    MulInvocation (mulAt base) := by
  let small := productView base entry
  have dst : field (small.readReg64 .x2) = site.destination c.cpu := geo.output
  have src : field (small.readReg64 .x0) = site.left c.cpu := geo.left
  have right : field (small.readReg64 .x1) = xArea c.cpu := geo.right
  have temp : mulFrame small = productFrame c.cpu := geo.frame
  have dstFrame (p : Address) (h : (field (small.readReg64 .x2)).Contains p) : (frame c.cpu).Contains p := by
    rw [dst] at h
    exact site.destination_inside c h
  have tmpFrame (p : Address) (h : (mulFrame small).Contains p) : (frame c.cpu).Contains p := by
    rw [temp] at h
    exact local_inside c 1104 32 (by decide) h
  have codeAway {p : Address} (h : (frame c.cpu).Contains p) (which : (mulCode (mulAt base)).Contains p) : False :=
    c.separated p (.inr h) (.inr (.inl ⟨.multiply, which⟩))
  have constantsAway {p : Address} (h : (frame c.cpu).Contains p)
      (which : (mulConstants (mulAt base)).Contains p) : False :=
    c.separated p (.inr h) (.inr (.inr ⟨.multiplyModulus, which⟩))
  have rightApart : (field (small.readReg64 .x2)).Disjoint (field (small.readReg64 .x1)) := by
    rw [dst, right]
    exact site.destination_right_disjoint c
  have permissions := view_scoped (mulScope (mulAt base) entry) entry.mem
  refine {
    cpu := small
    pc := pc
    live := live
    codeLoaded := mul_loaded c ctx
    codeExtent := c.validCode .multiply
    constantsExtent := c.validLiteral .multiplyModulus
    constantsMatch := ?_
    inverseMatch := ?_
    valid := ?_
    resultExtent := dst.symm ▸ site.destination_valid c
    leftExtent := src.symm ▸ site.left_valid c
    rightExtent := right.symm ▸ local_valid c 1136 48 (by decide)
    stackExtent := temp.symm ▸ local_valid c 1104 32 (by decide)
    codeDisjoint := fun p h => codeAway (dstFrame p h.1) h.2
    constantsDisjoint := fun p h => constantsAway (dstFrame p h.1) h.2
    leftDisjoint := ?_
    rightDisjoint := rightApart
    stackCode := fun p h => codeAway (tmpFrame p h.1) h.2
    stackConstants := fun p h => constantsAway (tmpFrame p h.1) h.2
    stackLeft := by
      change (mulFrame small).Disjoint (field (small.readReg64 .x0))
      rw [temp, src]
      exact site.left_apart c
    stackRight := by
      change (mulFrame small).Disjoint (field (small.readReg64 .x1))
      rw [temp, right]
      exact local_disjoint c 1104 32 1136 48 (by decide) (by decide)
    stackOutput := by
      change (mulFrame small).Disjoint (field (small.readReg64 .x2))
      rw [temp, dst]
      exact site.destination_apart c
    alignedResult := ?_
    alignedLeft := ?_
    alignedRight := ?_
    alignedStack := ?_
    alignedReturn := ?_
    readLeft := ?_
    readRight := ?_
    readConstants := ?_
    writeResult := ?_
    readStack := ?_
    writeStack := ?_
    permissions := (product_scope_view base entry).symm ▸ permissions }
  · change readWords (productView base entry).mem (literalArea base .multiplyModulus).base = _
    rw [productView, view_mem, field_words_view,
      ctx.literal_words c .multiplyModulus (by change 48 ≤ 56; decide)]
    exact c.constants.directModulus .multiplyModulus (by simp)
  · change (productView base entry).mem.read64 ((literalArea base .multiplyModulus).base + 48#64) = _
    rw [productView, view_mem, restricted_read64,
      ctx.literal_word c .multiplyModulus 48 (by change 56 ≤ 56; decide)]
    exact c.constants.mulInverse .multiplyModulus (by simp)
  · have addr := congrArg Region.base right
    change (readWords (productView base entry).mem (small.readReg64 .x1)).value < modulus
    change small.readReg64 .x1 = (xArea c.cpu).base at addr
    rw [addr, productView, view_mem, field_words_view]
    exact canonical
  · change (field (small.readReg64 .x2)).Disjoint (field (small.readReg64 .x0))
    rw [dst, src]
    exact site.destination_left_disjoint c
  · change (field (small.readReg64 .x2)).base.toNat % 8 = 0
    rw [dst]
    exact site.destination_aligned c
  · change (field (small.readReg64 .x0)).base.toNat % 8 = 0
    rw [src]
    exact site.left_aligned c
  · change (field (small.readReg64 .x1)).base.toNat % 8 = 0
    rw [right]
    exact x_aligned c
  · change (entry.sp - 32#64) &&& 15#64 = 0#64
    rw [sp, workingStack, BitVec.sub_sub]
    exact local_aligned c 336#64 (by decide)
  · change (entry.readReg64 .lr).toNat % 4 = 0
    rw [link]
    exact product_link_aligned c site
  · intro p held
    have area : (site.left c.cpu).Contains p := src ▸ held
    exact field_read_view (field_read_protected entry (.inl held))
      (ctx.read p (c.readFrame p (site.left_inside c area)))
  · intro p held
    have area : (xArea c.cpu).Contains p := right ▸ held
    exact field_read_view (field_read_protected entry (.inr held))
      (ctx.read p (c.readFrame p (local_inside c 1136 48 (by decide) area)))
  · intro p held
    exact field_read_view (.inl (.inr (.inl held))) (ctx.read p (c.readLiteral .multiplyModulus p held))
  · intro p held
    exact field_write_view (.inl held) (ctx.write p (c.writeFrame p (dstFrame p held)))
  · intro p held
    exact field_read_view (.inr (.inr held)) (ctx.read p (c.readFrame p (tmpFrame p held)))
  · intro p held
    exact field_write_view (.inr held) (ctx.write p (c.writeFrame p (tmpFrame p held)))

end Crypto.BlsG1Uncompress.ARM64
