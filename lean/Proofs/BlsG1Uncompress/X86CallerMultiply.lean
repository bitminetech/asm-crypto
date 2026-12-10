import Proofs.BlsG1Uncompress.X86CallerParserRoute
import Proofs.BlsG1Uncompress.X86MultiplyEntered

set_option maxRecDepth 24000
set_option maxHeartbeats 1500000

namespace Crypto.BlsG1Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFpNeg (modulusWords)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlices_disjoint)

inductive CallerProduct where
  | square | cube

def CallerProduct.left : CallerProduct → Nat
  | .square => 0
  | .cube => 144

def CallerProduct.out : CallerProduct → Nat
  | .square => 144
  | .cube => 48

def CallerProduct.resume : CallerProduct → Nat
  | .square => 0x1ad
  | .cube => 0x1c6

def CallerProduct.offset : CallerProduct → Nat
  | .square => 0x198
  | .cube => 0x1ad

def CallerProduct.target (fast : Bool) (base : Val) : Val :=
  if fast then adxMultiplyAt base else standardMultiplyAt base

theorem caller_product_geometry {base : Val} {s t entry : Cpu} {fast : Bool} (site : CallerProduct)
    (stack : t.regs.get .rsp = s.regs.get .rsp - 264#64)
    (call : MultiplyEntered t entry (CallerProduct.target fast base)
      (base + BitVec.ofNat 64 site.resume) (BitVec.ofNat 64 site.left) 0 (BitVec.ofNat 64 site.out)) :
    Region.mk (entry.regs.get .rdi) 48 = regionSlice (callerFrame s) (1104 + site.left) 48 ∧
    Region.mk (entry.regs.get .rsi) 48 = regionSlice (callerFrame s) 1104 48 ∧
    Region.mk (entry.regs.get .rdx) 48 = regionSlice (callerFrame s) (1104 + site.out) 48 ∧
    Region.mk (entry.regs.get .rsp - 56#64) 64 = regionSlice (callerFrame s) 1040 64 ∧
    Region.mk (entry.regs.get .rsp - 56#64) 56 = regionSlice (callerFrame s) 1040 56 ∧
    Region.mk (entry.regs.get .rsp) 8 = regionSlice (callerFrame s) 1096 8 := by
  simp only [call.operandA, call.operandB, call.output, call.stack, stack, regionSlice]
  cases site <;> simp only [CallerProduct.left, CallerProduct.out, Region.mk.injEq, and_true] <;>
    repeat (first | constructor | bv_omega)

theorem caller_window_aligned {base : Val} {rights : Authority} {s : Cpu} {fast : Bool}
    (resources : CallerResources fast base rights s) (off : Nat) (fits : off ≤ 1368)
    (aligned : off % 8 = 0) :
    ((regionSlice (callerFrame s) off 48).base).toNat % 8 = 0 := by
  have lower := resources.stackAvailable
  have stk := resources.stackAligned
  change (s.regs.get .rsp - 1368#64 + BitVec.ofNat 64 off).toNat % 8 = 0
  have noUnder : (1368#64 : Val) ≤ s.regs.get .rsp := by
    rw [BitVec.le_def]; exact lower
  rw [BitVec.toNat_add, BitVec.toNat_sub_of_le noUnder]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by decide : 1368 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : off < 2 ^ 64)]
  rw [Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64)]
  omega

theorem caller_frame_slice_read {base : Val} {rights : Authority} {s : Cpu} {fast : Bool}
    (resources : CallerResources fast base rights s) (off len : Nat) (fits : off + len ≤ 1368)
    (p : Val) (held : (regionSlice (callerFrame s) off len).Contains p) :
    canonical p = true ∧ (callerAuthority fast base s rights).readable p :=
  caller_read resources p (Or.inr (caller_slice resources off len fits p held))


section
open Crypto.BlsFpMul.X86_64.StandardCall

def callerStandardMultiply {base : Val} {rights : Authority} {s t entry : Cpu} {events}
    (resources : CallerResources false base rights s) (site : CallerProduct)
    (stack : t.regs.get .rsp = s.regs.get .rsp - 264#64)
    (call : MultiplyEntered t entry (CallerProduct.target false base)
      (base + BitVec.ofNat 64 site.resume) (BitVec.ofNat 64 site.left) 0 (BitVec.ofNat 64 site.out))
    (path : LinkedReplay (completeFamily false base) (callerAuthority false base s rights) s events entry)
    (bound : (readLimbs entry.mem (rightRegion entry).base).value < Crypto.BlsFpNeg.modulus) :
    Invocation (CallerProduct.target false base) := by
  let callee := CallerProduct.target false base
  let i := parserProductImage false
  let outer := callerAuthority false base s rights
  let scope := callScope callee entry
  let rights' := parserAuthority outer scope (codeRegion callee).Contains
  have geometry := caller_product_geometry site stack call
  have l : leftRegion entry = _ := geometry.1
  have r : rightRegion entry = _ := geometry.2.1
  have o : resultRegion entry = _ := geometry.2.2.1
  have w : stackRegion entry = _ := geometry.2.2.2.1
  have sc : scratchRegion entry = _ := geometry.2.2.2.2.1
  have ret : linkRegion entry = _ := geometry.2.2.2.2.2
  have poolEq : poolRegion callee = linkedLiteral false base .parserModulus := by
    change poolRegion (standardMultiplyAt base) =
      poolRegion (Crypto.BlsFpFromBytes.StandardX86_64.multiplyBase (standardParseAt base))
    rw [standard_parser_multiply_image]
  have codeEq : codeRegion callee = imageRegion false base i := by
    change codeRegion (standardMultiplyAt base) =
      codeRegion (Crypto.BlsFpFromBytes.StandardX86_64.multiplyBase (standardParseAt base))
    rw [standard_parser_multiply_image]
  have frameValid := caller_frame_valid resources
  have own (off len : Nat) (fits : off + len ≤ 1368) :
      (regionSlice (callerFrame s) off len).Valid :=
    regionSlice_valid _ off len frameValid fits
  have sep (off len other otherLen : Nat) (order : off + len ≤ other) (fits : other + otherLen ≤ 1368) :
      (regionSlice (callerFrame s) off len).Disjoint (regionSlice (callerFrame s) other otherLen) :=
    regionSlices_disjoint _ off len other otherLen frameValid order fits
  have resultLeft : (resultRegion entry).Disjoint (leftRegion entry) := by
    rw [o, l]
    cases site
    · exact fun p h => sep 1104 48 1248 48 (by decide) (by decide) p h.symm
    · exact sep 1152 48 1248 48 (by decide) (by decide)
  have resultRight : (resultRegion entry).Disjoint (rightRegion entry) := by
    rw [o, r]
    cases site
    · exact fun p h => sep 1104 48 1248 48 (by decide) (by decide) p h.symm
    · exact fun p h => sep 1104 48 1152 48 (by decide) (by decide) p h.symm
  refine {
    cpu := entry
    authority := rights'
    pc := call.pc
    live := call.live
    code := ?_
    stackAligned := call.stack.symm ▸ (parser_stage_align resources stack).1
    leftAligned := ?_
    rightAligned := ?_
    resultAligned := ?_
    poolAligned := poolEq.symm ▸ resources.image.literalAligned .parserModulus
    codeExtent := codeEq.symm ▸ resources.image.codeValid i
    codeAccess := ?_
    executableReadOnly := ?_
    left := ⟨l.symm ▸ own _ _ (by cases site <;> decide), ?_⟩
    right := ⟨r.symm ▸ own _ _ (by decide), ?_⟩
    pool := ⟨poolEq.symm ▸ resources.image.literalValid .parserModulus, ?_⟩
    stackExtent := w.symm ▸ own _ _ (by decide)
    stackResult := ?_
    scratch := ⟨sc.symm ▸ own _ _ (by decide), ?_⟩
    scratchWrite := ?_
    scratchLeft := ?_
    scratchRight := by rw [sc, r]; exact sep _ _ _ _ (by decide) (by decide)
    scratchPool := by rw [sc, poolEq]; exact caller_literal_disjoint resources 1040 56 (by decide) _
    link := ⟨ret.symm ▸ own _ _ (by decide), ?_⟩
    resultExtent := o.symm ▸ own _ _ (by cases site <;> decide)
    resultWrite := ?_
    permissions := parser_authority_scoped _ _ _ (fun _ h => Or.inl (Or.inl h))
    returnCanonical := ?_
    modulusImage := ?_
    inverseImage := ?_
    leftAlias := resultLeft
    rightAlias := resultRight
    rightBound := bound }
  · have h := caller_image_kept resources path i
    change loaded (Crypto.BlsFpFromBytes.StandardX86_64.multiplyBase (standardParseAt base)) entry at h
    rw [standard_parser_multiply_image] at h
    exact h
  · rw [l]; exact caller_window_aligned resources _ (by cases site <;> decide) (by cases site <;> decide)
  · rw [r]; exact caller_window_aligned resources _ (by decide) (by decide)
  · rw [o]; exact caller_window_aligned resources _ (by cases site <;> decide) (by cases site <;> decide)
  · intro p held
    have linked : linkedCode false base p := ⟨i, codeEq ▸ held⟩
    exact ⟨resources.canonicalBorrow p (Or.inl (Or.inr (Or.inr (Or.inl linked)))),
      ⟨resources.executeCode p linked, linked⟩, held⟩
  · intro p hx hw
    exact caller_code_readonly resources p hx.1 hw.1
  · intro p held
    have rd := caller_frame_slice_read resources _ _ (by cases site <;> decide) p (l ▸ held)
    exact ⟨rd.1, rd.2, Or.inl (Or.inr (Or.inr (Or.inr ⟨Or.inl held, fun h => resultLeft _ ⟨h, held⟩⟩)))⟩
  · intro p held
    have rd := caller_frame_slice_read resources _ _ (by decide) p (r ▸ held)
    exact ⟨rd.1, rd.2, Or.inl (Or.inr (Or.inr (Or.inr ⟨Or.inr held, fun h => resultRight _ ⟨h, held⟩⟩)))⟩
  · intro p held
    have rd := caller_literal_read resources .parserModulus p (poolEq ▸ held)
    exact ⟨rd.1, rd.2, Or.inl (Or.inr (Or.inl held))⟩
  · rw [w, o]; exact sep _ _ _ _ (by cases site <;> decide) (by cases site <;> decide)
  · intro p held
    have rd := caller_frame_slice_read resources 1040 56 (by decide) p (sc ▸ held)
    exact ⟨rd.1, rd.2, Or.inr (Or.inr held)⟩
  · intro p held
    have wr := caller_write resources p (caller_slice resources 1040 56 (by decide) p (sc ▸ held))
    exact ⟨wr.1, wr.2, Or.inr held⟩
  · rw [sc, l]; exact sep _ _ _ _ (by cases site <;> decide) (by cases site <;> decide)
  · intro p held
    have rd := caller_frame_slice_read resources 1096 8 (by decide) p (ret ▸ held)
    exact ⟨rd.1, rd.2, Or.inl (Or.inr (Or.inr (Or.inl held)))⟩
  · intro p held
    have wr := caller_write resources p (caller_slice resources _ _ (by cases site <;> decide) p (o ▸ held))
    exact ⟨wr.1, wr.2, Or.inl held⟩
  · rw [call.memory, call.stack, Crypto.X86_64.read64_write64]
    exact caller_wrapper_target resources site.resume (by cases site <;> decide +kernel)
  · have h := caller_literal_words resources path .parserModulus (by change 48 ≤ 56; decide)
    rw [← poolEq] at h
    change Crypto.BlsFpNeg.ARM64.readWords (byteView entry.mem) (modulusAddress callee) = Crypto.BlsFpNeg.modulusWords at h
    unfold Crypto.BlsFpMul.X86_64.StandardCall.modulusWords
    simpa only [Crypto.BlsFpNeg.ARM64.readWords, ← byteView_read64] using h
  · unfold constantWord
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    change entry.mem.readSize .q ((poolRegion callee).base + 48#64) = _
    rw [poolEq]
    exact (caller_literal_word resources path .parserModulus 48 (by change 48 + 8 ≤ 56; decide)).trans
      (resources.image.inverse .parserModulus (by simp))

end
section
open Crypto.BlsFpMul.X86_64.ADX

def callerADXMultiply {base : Val} {rights : Authority} {s t entry : Cpu} {events}
    (resources : CallerResources true base rights s) (site : CallerProduct)
    (stack : t.regs.get .rsp = s.regs.get .rsp - 264#64)
    (call : MultiplyEntered t entry (CallerProduct.target true base)
      (base + BitVec.ofNat 64 site.resume) (BitVec.ofNat 64 site.left) 0 (BitVec.ofNat 64 site.out))
    (path : LinkedReplay (completeFamily true base) (callerAuthority true base s rights) s events entry)
    (bound : (readLimbs entry.mem (rightRegion entry).base).value < Crypto.BlsFpNeg.modulus) :
    Invocation (CallerProduct.target true base) := by
  let callee := CallerProduct.target true base
  let i := parserProductImage true
  let outer := callerAuthority true base s rights
  let scope := callScope callee entry
  let rights' := parserAuthority outer scope (codeRegion callee).Contains
  have geometry := caller_product_geometry site stack call
  have l : leftRegion entry = _ := geometry.1
  have r : rightRegion entry = _ := geometry.2.1
  have o : resultRegion entry = _ := geometry.2.2.1
  have w : stackRegion entry = _ := geometry.2.2.2.1
  have sc : scratchRegion entry = _ := geometry.2.2.2.2.1
  have ret : linkRegion entry = _ := geometry.2.2.2.2.2
  have poolEq : poolRegion callee = linkedLiteral true base .parserModulus := by
    change poolRegion (adxMultiplyAt base) =
      poolRegion (Crypto.BlsFpFromBytes.StandardADXX86_64.multiplyBase (adxParseAt base))
    rw [show Crypto.BlsFpFromBytes.StandardADXX86_64.multiplyBase (adxParseAt base) = adxMultiplyAt base from adx_parser_multiply_image base]
  have codeEq : codeRegion callee = imageRegion true base i := by
    change codeRegion (adxMultiplyAt base) =
      codeRegion (Crypto.BlsFpFromBytes.StandardADXX86_64.multiplyBase (adxParseAt base))
    rw [show Crypto.BlsFpFromBytes.StandardADXX86_64.multiplyBase (adxParseAt base) = adxMultiplyAt base from adx_parser_multiply_image base]
  have frameValid := caller_frame_valid resources
  have own (off len : Nat) (fits : off + len ≤ 1368) :
      (regionSlice (callerFrame s) off len).Valid :=
    regionSlice_valid _ off len frameValid fits
  have sep (off len other otherLen : Nat) (order : off + len ≤ other) (fits : other + otherLen ≤ 1368) :
      (regionSlice (callerFrame s) off len).Disjoint (regionSlice (callerFrame s) other otherLen) :=
    regionSlices_disjoint _ off len other otherLen frameValid order fits
  have resultLeft : (resultRegion entry).Disjoint (leftRegion entry) := by
    rw [o, l]
    cases site
    · exact fun p h => sep 1104 48 1248 48 (by decide) (by decide) p h.symm
    · exact sep 1152 48 1248 48 (by decide) (by decide)
  have resultRight : (resultRegion entry).Disjoint (rightRegion entry) := by
    rw [o, r]
    cases site
    · exact fun p h => sep 1104 48 1248 48 (by decide) (by decide) p h.symm
    · exact fun p h => sep 1104 48 1152 48 (by decide) (by decide) p h.symm
  refine {
    cpu := entry
    authority := rights'
    pc := call.pc
    live := call.live
    code := ?_
    stackAligned := call.stack.symm ▸ (parser_stage_align resources stack).1
    leftAligned := ?_
    rightAligned := ?_
    resultAligned := ?_
    poolAligned := poolEq.symm ▸ resources.image.literalAligned .parserModulus
    codeExtent := codeEq.symm ▸ resources.image.codeValid i
    codeAccess := ?_
    executableReadOnly := ?_
    left := ⟨l.symm ▸ own _ _ (by cases site <;> decide), ?_⟩
    right := ⟨r.symm ▸ own _ _ (by decide), ?_⟩
    pool := ⟨poolEq.symm ▸ resources.image.literalValid .parserModulus, ?_⟩
    stackExtent := w.symm ▸ own _ _ (by decide)
    stackResult := ?_
    scratch := ⟨sc.symm ▸ own _ _ (by decide), ?_⟩
    scratchWrite := ?_
    scratchLeft := ?_
    scratchRight := by rw [sc, r]; exact sep _ _ _ _ (by decide) (by decide)
    scratchPool := by rw [sc, poolEq]; exact caller_literal_disjoint resources 1040 56 (by decide) _
    link := ⟨ret.symm ▸ own _ _ (by decide), ?_⟩
    resultExtent := o.symm ▸ own _ _ (by cases site <;> decide)
    resultWrite := ?_
    permissions := parser_authority_scoped _ _ _ (fun _ h => Or.inl (Or.inl h))
    returnCanonical := ?_
    modulusImage := ?_
    inverseImage := ?_
    leftAlias := resultLeft
    rightAlias := resultRight
    rightBound := bound }
  · have h := caller_image_kept resources path i
    change loaded (Crypto.BlsFpFromBytes.StandardADXX86_64.multiplyBase (adxParseAt base)) entry at h
    rw [show Crypto.BlsFpFromBytes.StandardADXX86_64.multiplyBase (adxParseAt base) = adxMultiplyAt base from adx_parser_multiply_image base] at h
    exact h
  · rw [l]; exact caller_window_aligned resources _ (by cases site <;> decide) (by cases site <;> decide)
  · rw [r]; exact caller_window_aligned resources _ (by decide) (by decide)
  · rw [o]; exact caller_window_aligned resources _ (by cases site <;> decide) (by cases site <;> decide)
  · intro p held
    have linked : linkedCode true base p := ⟨i, codeEq ▸ held⟩
    exact ⟨resources.canonicalBorrow p (Or.inl (Or.inr (Or.inr (Or.inl linked)))),
      ⟨resources.executeCode p linked, linked⟩, held⟩
  · intro p hx hw
    exact caller_code_readonly resources p hx.1 hw.1
  · intro p held
    have rd := caller_frame_slice_read resources _ _ (by cases site <;> decide) p (l ▸ held)
    exact ⟨rd.1, rd.2, Or.inl (Or.inr (Or.inr (Or.inr ⟨Or.inl held, fun h => resultLeft _ ⟨h, held⟩⟩)))⟩
  · intro p held
    have rd := caller_frame_slice_read resources _ _ (by decide) p (r ▸ held)
    exact ⟨rd.1, rd.2, Or.inl (Or.inr (Or.inr (Or.inr ⟨Or.inr held, fun h => resultRight _ ⟨h, held⟩⟩)))⟩
  · intro p held
    have rd := caller_literal_read resources .parserModulus p (poolEq ▸ held)
    exact ⟨rd.1, rd.2, Or.inl (Or.inr (Or.inl held))⟩
  · rw [w, o]; exact sep _ _ _ _ (by cases site <;> decide) (by cases site <;> decide)
  · intro p held
    have rd := caller_frame_slice_read resources 1040 56 (by decide) p (sc ▸ held)
    exact ⟨rd.1, rd.2, Or.inr (Or.inr held)⟩
  · intro p held
    have wr := caller_write resources p (caller_slice resources 1040 56 (by decide) p (sc ▸ held))
    exact ⟨wr.1, wr.2, Or.inr held⟩
  · rw [sc, l]; exact sep _ _ _ _ (by cases site <;> decide) (by cases site <;> decide)
  · intro p held
    have rd := caller_frame_slice_read resources 1096 8 (by decide) p (ret ▸ held)
    exact ⟨rd.1, rd.2, Or.inl (Or.inr (Or.inr (Or.inl held)))⟩
  · intro p held
    have wr := caller_write resources p (caller_slice resources _ _ (by cases site <;> decide) p (o ▸ held))
    exact ⟨wr.1, wr.2, Or.inl held⟩
  · rw [call.memory, call.stack, Crypto.X86_64.read64_write64]
    exact caller_wrapper_target resources site.resume (by cases site <;> decide +kernel)
  · have h := caller_literal_words resources path .parserModulus (by change 48 ≤ 56; decide)
    rw [← poolEq] at h
    change Crypto.BlsFpNeg.ARM64.readWords (byteView entry.mem) (modulusAddress callee) = Crypto.BlsFpNeg.modulusWords at h
    unfold Crypto.BlsFpMul.X86_64.ADX.modulusWords
    simpa only [Crypto.BlsFpNeg.ARM64.readWords, ← byteView_read64] using h
  · unfold constantWord
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    change entry.mem.readSize .q ((poolRegion callee).base + 48#64) = _
    rw [poolEq]
    exact (caller_literal_word resources path .parserModulus 48 (by change 48 + 8 ≤ 56; decide)).trans
      (resources.image.inverse .parserModulus (by simp))

end
end Crypto.BlsG1Uncompress.X86_64
