import Proofs.BlsSkToPk.ARMToCompress

namespace Crypto.BlsSkToPk.ARM64
open Arm64 (State)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsG1Compress.ARM64 (Caller AffineConstants poolMember exponentArea oneArea modulusArea
  signLiteral codeMember)
open Crypto.BlsG1Uncompress.ARM64 (words_of_same_cells word_of_same_cells)
open Crypto.BlsFp2Inverse.ARM64 (keeps_read keeps_write)
open Crypto.Baseline (Region)

set_option maxRecDepth 18000
set_option maxHeartbeats 4400000

variable {base : Address} {s t : State}

theorem compression_literals (c : CompressionData base s)
    (same : ∀ p, poolMember base p → t.mem.cells p = s.mem.cells p) :
    AffineConstants base t ∧
    BlsFpNeg.ARM64.readWords t.mem (signLiteral base).base = BlsFpNeg.modulusWords ∧
    t.mem.read64 ((signLiteral base).base + 48#64) = BitVec.ofNat 64 BlsFpMul.negInverse := by
  have v := c.values
  have ex := words_of_same_cells _ v.exponentValid (by change 48 ≤ 48;decide)
    (fun p h => same p (.inl (.inl h)))
  have one := words_of_same_cells _ v.oneValid (by change 48 ≤ 48;decide)
    (fun p h => same p (.inl (.inr (.inl h))))
  have m (p : Address) (h : (modulusArea base).Contains p) := same p (.inl (.inr (.inr h)))
  have z (p : Address) (h : (signLiteral base).Contains p) := same p (.inr (.inr h))
  exact ⟨⟨v.exponentValid,v.exponentAligned,v.oneValid,v.modulusValid,v.modulusAligned,
    by rw [ex];exact v.exponentValue,by rw [one];exact v.oneValue,
    (words_of_same_cells _ v.modulusValid (by change 48 ≤ 56;decide) m).trans v.modulusValue,
    (word_of_same_cells _ v.modulusValid 48 (by change 48+8 ≤ 56;decide) m).trans v.inverseValue⟩,
    (words_of_same_cells _ c.signValid (by change 48 ≤ 56;decide) z).trans c.modulus,
    (word_of_same_cells _ c.signValid 48 (by change 48+8 ≤ 56;decide) z).trans c.inverse⟩

theorem low_align (r : Resources base s) : ((layoutAt s).low).toNat % 16 = 0 := by
  have e := congrArg BitVec.toNat (BlsG1Double.ARM64.aligned_sub s.sp 416#64
    (beq_iff_eq.mp r.aligned) (by decide))
  rw [BitVec.toNat_and] at e
  change ((layoutAt s).low).toNat &&& (2^4-1) = 0 at e
  rw [Nat.and_two_pow_sub_one_eq_mod] at e
  exact e

theorem AtCompress.parts (h : AtCompress base s t) :
    BlsG1Compress.ARM64.input t = (layoutAt s).part 2128 144 ∧
    BlsG1Compress.ARM64.output t = Crypto.BlsSkToPk.ARM64.output s ∧
    BlsG1Compress.ARM64.frame t = compressStack s := by
  refine ⟨?_,?_,?_⟩
  · rw [BlsG1Compress.ARM64.input,h.input];exact (layoutAt s).result_eq.symm
  · rw [BlsG1Compress.ARM64.output,h.output];rfl
  · rw [BlsG1Compress.ARM64.frame,h.stack,compress_area]

theorem AtCompress.noWrite (h : AtCompress base s t) (r : Resources base s) (p : Address)
    (x : (BlsG1Compress.ARM64.scope (compressBase base) t).exclusive p) :
    ¬(scopeAt base s).shared p := by
  rcases x with o|f
  · rw [h.parts.2.1] at o
    exact fun y => r.outputSeparate p o (.inl y)
  · rw [h.parts.2.2] at f
    exact r.stackSeparate p (r.good.inside 464 1488 (by change _ ≤ 2368;decide) p f)

theorem Resources.compressShared (r : Resources base s) (p : Address)
    (x : codeMember (compressBase base) p ∨ poolMember (compressBase base) p) :
    (scopeAt base s).shared p :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inr x))))))

def compressionCaller {e} (r : Resources base s) (ok : accepted (key s) = true)
    (run : LinkedExecution (imageAt base) s e t) (h : AtCompress base s t) : Caller (compressBase base) := by
  have c := r.compression
  have same (p : Address) (x : poolMember (compressBase base) p) :=
    h.frame p (fun y => r.stackSeparate p y (r.compressShared p (.inr x)))
  have values := compression_literals c same
  have fit : 2128+144 ≤ (layoutAt s).bytes := by change _ ≤ 2368;decide
  have fit' : 464+1488 ≤ (layoutAt s).bytes := by change _ ≤ 2368;decide
  have a := h.parts
  have read (p : Address) (hit : (layoutAt s).area.Contains p) := keeps_read run _ _ (r.stackRead p hit)
  have write (p : Address) (hit : (layoutAt s).area.Contains p) := keeps_write run _ _ (r.stackWrite p hit)
  refine {
    cpu := t, atEntry := h.pc,live := h.live,alignedPC := c.aligned,alignedSP := ?_,alignedReturn := ?_
    alignedInput := ?_,alignedOutput := by rw [a.2.1];exact r.outputAligned
    stackAvailable := ?_
    validInput := by rw [a.1];exact r.good.extent _ _ fit
    validOutput := by rw [a.2.1];exact r.outputValid
    validCode := c.validCode
    apart := ?_,stackInput := ?_,stackOutput := ?_
    noCodeWrite := fun p x y => h.noWrite r p x (r.compressShared p (.inl y))
    noConstantWrite := fun p x y => h.noWrite r p x (r.compressShared p (.inr y))
    loaded := fun i => run.keeps_code (c.loaded i)
    readInput := by rw [a.1];exact fun p x => read p (r.good.inside _ _ fit p x)
    readOutput := by rw [a.2.1];exact fun p x => keeps_read run _ _ (r.outputRead p x)
    writeOutput := by rw [a.2.1];exact fun p x => keeps_write run _ _ (r.outputWrite p x)
    readFrame := by rw [a.2.2];exact fun p x => read p (r.good.inside _ _ fit' p x)
    writeFrame := by rw [a.2.2];exact fun p x => write p (r.good.inside _ _ fit' p x)
    readConstants := fun p x => keeps_read run _ _ (c.read p x)
    canonical := (compress_product h.value ok).1
    affineConstants := values.1,signLiteralValid := c.signValid,signLiteralAligned := c.signAligned
    signModulus := values.2.1,signInverse := values.2.2 }
  · apply beq_iff_eq.mpr
    rw [h.stack]
    exact BlsG1Double.ARM64.aligned_sub _ 416#64 (beq_iff_eq.mp r.aligned) (by decide)
  · rw [h.link,BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2^64),Nat.add_mod,r.entryAligned]
    decide
  · change (t.readReg64 .x0).toNat % 8 = 0
    rw [h.input,BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),Nat.add_mod,
      ← Nat.mod_mod_of_dvd (layoutAt s).low.toNat (by decide : 8 ∣ 16),low_align r]
    decide
  · rw [h.stack]
    have bound := r.space
    change 1488 ≤ (s.sp-416#64).toNat
    rw [BitVec.toNat_sub_of_le (by bv_omega)]
    change 1488 ≤ s.sp.toNat - 416
    omega
  · rw [a.1,a.2.1]
    exact fun p x => r.outputSeparate p x.2 (.inr (r.good.inside _ _ fit p x.1))
  · rw [a.1,a.2.2]
    exact fun p x => r.good.separate 464 1488 _ _ (by decide) fit p ⟨x.2,x.1⟩
  · rw [a.2.1,a.2.2]
    exact fun p x => r.outputSeparate p x.1 (.inr (r.good.inside _ _ fit' p x.2))

end Crypto.BlsSkToPk.ARM64
