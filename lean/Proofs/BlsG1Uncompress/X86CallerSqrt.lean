import Proofs.BlsG1Uncompress.X86CallerAdd

set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Uncompress.X86_64

open X86 hiding Image
open Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFpSqrt.X86_64.Standard
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset)

def sqrtImage (fast : Bool) : Image → CompleteImage fast
  | .sqrt => .inl (.inl ())
  | .power => .inl (.inr (.inl ()))
  | .multiply => parserProductImage fast

theorem sqrt_image_bytes (fast : Bool) (base : Val) (i : Image) :
    (completeFamily fast base).bytes (sqrtImage fast i) = imageInstructions fast i := by
  cases fast <;> cases i <;> rfl

theorem sqrt_image_address (fast : Bool) (base : Val) (i : Image) :
    (completeFamily fast base).address (sqrtImage fast i) = imageBase fast (afterCubeTarget base .sqrt) i := by
  cases i
  · rfl
  · rfl
  · cases fast
    · change Crypto.BlsFpFromBytes.StandardX86_64.multiplyBase (standardParseAt base) =
        multiplyAt false (afterCubeTarget base .sqrt)
      exact (standard_parser_multiply_image base).trans (standard_sqrt_multiply_image base).symm
    · change Crypto.BlsFpFromBytes.StandardADXX86_64.multiplyBase (adxParseAt base) =
        multiplyAt true (afterCubeTarget base .sqrt)
      exact (adx_parser_multiply_image base).trans (adx_sqrt_multiply_image base).symm

theorem sqrt_image_region (fast : Bool) (base : Val) (i : Image) :
    imageRegion fast base (sqrtImage fast i) = codeArea fast (afterCubeTarget base .sqrt) i := by
  unfold imageRegion codeArea
  dsimp only
  rw [sqrt_image_bytes, sqrt_image_address]

theorem caller_sqrt_target {fast : Bool} {base : Val} {s : Cpu} {rights : Authority}
    (res : CallerResources fast base rights s) (i : Image) (j : Nat)
    (fits : j < Crypto.Keccak256.byteLength (imageInstructions fast i)) :
    canonical (imageBase fast (afterCubeTarget base .sqrt) i + BitVec.ofNat 64 j) = true := by
  have h := ((caller_code_authority res (sqrtImage fast i)).code j (by rw [sqrt_image_bytes]; exact fits)).1
  rwa [sqrt_image_address] at h

theorem caller_sqrt_regions {base : Val} {s t entry : Cpu}
    (sp : t.regs.get .rsp = s.regs.get .rsp - 264#64) (e : AfterCubeEdge .sqrt base t entry) :
    inputArea entry = regionSlice (callerFrame s) 1248 48 ∧
    outputArea entry = regionSlice (callerFrame s) 1152 48 ∧
    returnArea entry = regionSlice (callerFrame s) 1096 8 ∧
    frame entry = regionSlice (callerFrame s) 0 1096 := by
  simp only [inputArea, outputArea, returnArea, frame, Crypto.HMACSHA256.stackRegion,
    e.left, e.right, AfterCubeSite.leftOffset, AfterCubeSite.rightAddress, e.stack, sp, regionSlice]
  repeat (first | constructor | (congr 1; bv_omega))

private theorem sqrt_pool_address (fast : Bool) (base : Val) :
    (linkedLiteral fast base .rootModulus).base =
      if fast then Crypto.BlsFpMul.X86_64.ADX.modulusAddress (multiplyAt true (afterCubeTarget base .sqrt))
      else Crypto.BlsFpMul.X86_64.StandardCall.modulusAddress (multiplyAt false (afterCubeTarget base .sqrt)) := by
  let child := afterCubeTarget base .sqrt
  cases fast
  · change Crypto.BlsFpMul.X86_64.StandardCall.modulusAddress
      (Crypto.BlsFpPow.X86_64.Standard.calleeBase false (powerAt false child)) =
        Crypto.BlsFpMul.X86_64.StandardCall.modulusAddress (multiplyAt false child)
    rw [product_base]
  · change Crypto.BlsFpMul.X86_64.ADX.modulusAddress
      (Crypto.BlsFpPow.X86_64.Standard.calleeBase true (powerAt true child)) =
        Crypto.BlsFpMul.X86_64.ADX.modulusAddress (multiplyAt true child)
    rw [product_base]

def callerSqrt {fast : Bool} {base : Val} {rights : Authority} {s t entry : Cpu} {events}
    (res : CallerResources fast base rights s) (sp : t.regs.get .rsp = s.regs.get .rsp - 264#64)
    (e : AfterCubeEdge .sqrt base t entry)
    (path : LinkedReplay (completeFamily fast base) (callerAuthority fast base s rights) s events entry)
    (bound : inputValue entry < modulus) : Invocation fast (afterCubeTarget base .sqrt) := by
  let callee := afterCubeTarget base .sqrt
  let outer := callerAuthority fast base s rights
  let localScope := scope fast callee entry
  let authority := parserAuthority outer localScope (fun p => ∃ i, (codeArea fast callee i).Contains p)
  have regions := caller_sqrt_regions sp e
  have rin := regions.1
  have rout := regions.2.1
  have rret := regions.2.2.1
  have rframe := regions.2.2.2
  have valid := caller_frame_valid res
  have sliceValid (off n : Nat) (fits : off + n ≤ 1368) :
      (regionSlice (callerFrame s) off n).Valid := regionSlice_valid _ _ _ valid fits
  have sliceApart (off n next m : Nat) (ordered : off + n ≤ next) (fits : next + m ≤ 1368) :
      (regionSlice (callerFrame s) off n).Disjoint (regionSlice (callerFrame s) next m) :=
    regionSlices_disjoint _ _ _ _ _ valid ordered fits
  have exposed (p : Val) (hit : localScope.exclusive p) : (callerScope fast base s).exclusive p := by
    rcases hit with w | o
    · exact caller_slice res 0 1096 (by decide) p (rframe ▸ w)
    · exact caller_slice res 1152 48 (by decide) p (rout ▸ o)
  have separation (p : Val) (hit : localScope.exclusive p) :
      ¬((∃ i, (codeArea fast callee i).Contains p) ∨ (exponentArea callee).Contains p ∨
        (oneArea fast callee).Contains p ∨ (poolArea fast callee).Contains p ∨ (returnArea entry).Contains p) := by
    rintro (⟨i, code⟩ | exp | one | pool | ret)
    · exact res.separate _ (exposed p hit) (Or.inr (Or.inr (Or.inl ⟨sqrtImage fast i, sqrt_image_region fast base i ▸ code⟩)))
    · exact res.separate _ (exposed p hit) (Or.inr (Or.inr (Or.inr ⟨.rootExponent, exp⟩)))
    · exact res.separate _ (exposed p hit) (Or.inr (Or.inr (Or.inr ⟨.rootOne, one⟩)))
    · exact res.separate _ (exposed p hit) (Or.inr (Or.inr (Or.inr ⟨.rootModulus, pool⟩)))
    · rcases hit with w | o
      · exact sliceApart 0 1096 1096 8 (by decide) (by decide) _ ⟨rframe ▸ w, rret ▸ ret⟩
      · exact sliceApart 1096 8 1152 48 (by decide) (by decide) _ ⟨rret ▸ ret, rout ▸ o⟩
  have inputRead (p : Val) (held : (inputArea entry).Contains p) :=
    caller_frame_slice_read res 1248 48 (by decide) p (rin ▸ held)
  have offsetCanonical (i : Image) (off : Nat) (fits : off < Crypto.Keccak256.byteLength (imageInstructions fast i)) :=
    caller_sqrt_target res i off fits
  refine {
    cpu := entry
    authority := authority
    pc := e.pc
    active := e.live
    loaded := ?_
    codeRights := ?_
    codeValid := fun i => sqrt_image_region fast base i ▸ res.image.codeValid (sqrtImage fast i)
    canonicalPower := ?_
    canonicalMultiply := ?_
    canonicalAfterPow := offsetCanonical .sqrt 39 (by cases fast <;> decide +kernel)
    canonicalAfterMul := offsetCanonical .sqrt 57 (by cases fast <;> decide +kernel)
    canonicalFailure := offsetCanonical .sqrt 286 (by cases fast <;> decide +kernel)
    canonicalReturn := ?_
    stackAvailable := ?_
    stackAligned := e.stack.symm ▸ (parser_stage_align res sp).1
    input := ⟨rin.symm ▸ sliceValid 1248 48 (by decide), ?_⟩
    returnSlot := ⟨rret.symm ▸ sliceValid 1096 8 (by decide), ?_⟩
    literal := ⟨res.image.literalValid .rootExponent, ?_⟩
    montgomeryOne := ⟨res.image.literalValid .rootOne, ?_⟩
    constants := ⟨res.image.literalValid .rootModulus, ?_⟩
    stackRead := ?_
    stackWrite := ?_
    outputValid := rout.symm ▸ sliceValid 1152 48 (by decide)
    outputWrite := ?_
    outputInput := by rw [rout, rin]; exact sliceApart _ _ _ _ (by decide) (by decide)
    stackInput := by rw [rframe, rin]; exact sliceApart _ _ _ _ (by decide) (by decide)
    stackOutput := by rw [rframe, rout]; exact sliceApart _ _ _ _ (by decide) (by decide)
    exclusiveShared := separation
    inputAligned := by rw [rin]; exact caller_window_aligned res 1248 (by decide) (by decide)
    outputAligned := by rw [rout]; exact caller_window_aligned res 1152 (by decide) (by decide)
    exponentAligned := res.image.literalAligned .rootExponent
    poolAligned := res.image.literalAligned .rootModulus
    inputReduced := bound
    exponentMatch := ?_
    oneMatch := ?_
    poolMatch := ?_
    inverseMatch := ?_
    permissions := parser_authority_scoped outer localScope _ (fun _ h => Or.inl (Or.inl h)) }
  · intro i
    have h := caller_image_kept res path (sqrtImage fast i)
    rwa [sqrt_image_bytes, sqrt_image_address] at h
  · intro i
    refine ⟨?_, fun p hx hw => separation p hw.2 (.inl hx.2)⟩
    intro j fits
    have g := (caller_code_authority res (sqrtImage fast i)).code j (by rw [sqrt_image_bytes]; exact fits)
    rw [sqrt_image_address] at g
    exact ⟨g.1, g.2, ⟨i, caller_region_contains_offset _ (sqrt_image_region fast base i ▸
      res.image.codeValid (sqrtImage fast i)) j fits⟩⟩
  · simpa only [imageBase, BitVec.add_zero] using offsetCanonical .power 0 (by cases fast <;> decide +kernel)
  · simpa only [imageBase, BitVec.add_zero] using offsetCanonical .multiply 0 (by cases fast <;> decide +kernel)
  · rw [e.stack, e.memory, Crypto.X86_64.read64_write64]
    exact caller_wrapper_target res 0x1f4 (by cases fast <;> decide +kernel)
  · rw [e.stack, sp, show s.regs.get .rsp - 264#64 - 8#64 = s.regs.get .rsp - 272#64 by bv_omega]
    have lower := res.stackAvailable
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 272 ≤ _; omega)]
    change 1096 ≤ (s.regs.get .rsp).toNat - 272
    omega
  · exact fun p held => ⟨(inputRead p held).1, (inputRead p held).2,
      .inl (.inr (.inr (.inr (.inr (.inr held)))))⟩
  · intro p held
    have h := caller_frame_slice_read res 1096 8 (by decide) p (rret ▸ held)
    exact ⟨h.1, h.2, .inl (.inr (.inr (.inr (.inr (.inl held)))))⟩
  · intro p held
    have h := caller_literal_read res .rootExponent p held
    exact ⟨h.1, h.2, .inl (.inr (.inl held))⟩
  · intro p held
    have h := caller_literal_read res .rootOne p held
    exact ⟨h.1, h.2, .inl (.inr (.inr (.inl held)))⟩
  · intro p held
    have h := caller_literal_read res .rootModulus p held
    exact ⟨h.1, h.2, .inl (.inr (.inr (.inr (.inl held))))⟩
  · intro p held
    have h := caller_frame_slice_read res 0 1096 (by decide) p (rframe ▸ held)
    exact ⟨h.1, h.2, .inr (.inl held)⟩
  · intro p held
    have h := caller_write res p (exposed p (.inl held))
    exact ⟨h.1, h.2, .inl held⟩
  · intro p held
    have h := caller_write res p (exposed p (.inr held))
    exact ⟨h.1, h.2, .inr held⟩
  · rw [native_limbs]
    change (Crypto.BlsFpNeg.ARM64.readWords (byteView entry.mem) (linkedLiteral fast base .rootExponent).base).value = _
    rw [caller_literal_words res path .rootExponent (by change 48 ≤ 48; decide)]
    decide +kernel
  · rw [native_limbs]
    change (Crypto.BlsFpNeg.ARM64.readWords (byteView entry.mem) (linkedLiteral fast base .rootOne).base).value = _
    rw [caller_literal_words res path .rootOne (by cases fast <;> change 48 ≤ 48 <;> decide)]
    decide +kernel
  · cases fast
    · have h := caller_literal_words res path .rootModulus (by change 48 ≤ 56; decide)
      have addr := sqrt_pool_address false base
      change (linkedLiteral false base .rootModulus).base =
        Crypto.BlsFpMul.X86_64.StandardCall.modulusAddress (multiplyAt false callee) at addr
      rw [addr] at h
      unfold Crypto.BlsFpMul.X86_64.StandardCall.modulusWords
      simpa only [Crypto.BlsFpNeg.ARM64.readWords, ← byteView_read64] using h
    · have h := caller_literal_words res path .rootModulus (by change 48 ≤ 56; decide)
      have addr := sqrt_pool_address true base
      change (linkedLiteral true base .rootModulus).base =
        Crypto.BlsFpMul.X86_64.ADX.modulusAddress (multiplyAt true callee) at addr
      rw [addr] at h
      unfold Crypto.BlsFpMul.X86_64.ADX.modulusWords
      simpa only [Crypto.BlsFpNeg.ARM64.readWords, ← byteView_read64] using h
  · cases fast
    · unfold Crypto.BlsFpMul.X86_64.StandardCall.constantWord
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
      have addr := sqrt_pool_address false base
      change (linkedLiteral false base .rootModulus).base =
        Crypto.BlsFpMul.X86_64.StandardCall.modulusAddress (multiplyAt false callee) at addr
      change entry.mem.readSize .q
        (Crypto.BlsFpMul.X86_64.StandardCall.modulusAddress (multiplyAt false callee) + 48#64) = _
      rw [← addr]
      exact (caller_literal_word res path .rootModulus 48 (by change 48 + 8 ≤ 56; decide)).trans
        (res.image.inverse .rootModulus (by simp))
    · unfold Crypto.BlsFpMul.X86_64.ADX.constantWord
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
      have addr := sqrt_pool_address true base
      change (linkedLiteral true base .rootModulus).base =
        Crypto.BlsFpMul.X86_64.ADX.modulusAddress (multiplyAt true callee) at addr
      change entry.mem.readSize .q
        (Crypto.BlsFpMul.X86_64.ADX.modulusAddress (multiplyAt true callee) + 48#64) = _
      rw [← addr]
      exact (caller_literal_word res path .rootModulus 48 (by change 48 + 8 ≤ 56; decide)).trans
        (res.image.inverse .rootModulus (by simp))

end Crypto.BlsG1Uncompress.X86_64

