import Proofs.BlsSkToPk.X86ADXMulShift

namespace Crypto.BlsG1Mul.Standard.X86_64.ADX
open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Double (pointRegion pointValue onCurve decode)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFp12Conjugate (slice_valid slice_inside)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsG1Mul.Standard.X86_64 (childWorkspace work_slice saved_slice owned_slice link_slice
  work_inside_owned saved_inside_owned capture_frame loaded_from_cells pool_words_from_cells pool_inverse_from_cells
  clippedAuthority clipped_code_authority clipped_scoped clipped_readable clipped_writable)
set_option maxRecDepth 19000
set_option maxHeartbeats 5400000



open Crypto.BlsSkToPk.X86_64 (AtMul layoutAt)

open Crypto.BlsSkToPk.X86_64 (ParserResources mulBase)
open Crypto.BlsSkToPk (generator_curve)

def SkStatic.caller {base : Val} {s t : Cpu} {a : Authority} (r : SkStatic (mulBase base) s a)
    (h : AtMul base s t) (res : ParserResources base a s) (live : s.ms = none)
    (apart : ∀ p, imageAt (mulBase base) p ∨ literalAt (mulBase base) p → ¬(layoutAt s).area.Contains p)
    (ret : canonical (base+311#64) = true) : Call (mulBase base) := by
  have g := res.space
  have k := r.shift h g live apart
  have st := h.areas.1
  have ln := h.areas.2.1
  have pt := h.areas.2.2.1
  have sc := h.areas.2.2.2.1
  have ot := h.areas.2.2.2.2
  change pointInput t = (layoutAt s).part 1920 144 at pt
  change pointOutput t = (layoutAt s).part 2064 144 at ot
  change scalarInput t = (layoutAt s).part 1888 32 at sc
  have fit₀ : 0+1880 ≤ (layoutAt s).bytes := by change _ ≤ 2264;decide
  have fit₁ : 1880+8 ≤ (layoutAt s).bytes := by change _ ≤ 2264;decide
  have fit₂ : 1888+32 ≤ (layoutAt s).bytes := by change _ ≤ 2264;decide
  have fit₃ : 1920+144 ≤ (layoutAt s).bytes := by change _ ≤ 2264;decide
  have fit₄ : 2064+144 ≤ (layoutAt s).bytes := by change _ ≤ 2264;decide
  have pair : stackAndLink t = (layoutAt s).part 0 1888 :=
    congrArg (fun x : Val => (⟨x,1888⟩ : Region)) (congrArg Region.base st)
  have aligned := res.align
  have space : 2264 ≤ (s.regs.get .rsp).toNat := g.room
  have low : (layoutAt s).low.toNat % 16 = 0 := by
    change (s.regs.get .rsp - 376#64).toNat % 16 = 0
    rw [BitVec.toNat_sub_of_le (by bv_omega)]
    change ((s.regs.get .rsp).toNat - 376) % 16 = 0
    omega
  have valid := (BlsG1Mul.decoded_point (h.values g).1).1
  have eq := (BlsG1Mul.decoded_point (h.values g).1).2
  refine ⟨t,a,h.pc,h.live,k.loaded,k.imageValid,k.codeAccess,?_,k.doublePoolValid,k.addPoolValid,
    k.oneValid,k.literalRead,k.doubleModulus,k.addModulus,k.doubleInverse,k.addInverse,k.one,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,k.doubleTarget,k.addTarget,
    k.doubleCallee,k.doubleResume,k.addCallee,k.addResume,k.addDouble,k.addSelector,k.doubleReturn,k.selectorReturn,
    valid,by rw [eq];exact .inr generator_curve⟩
  · intro p hit exclusive
    apply apart p hit
    rcases exclusive with x|x
    · rw [ot] at x;exact g.inside _ _ fit₄ p x
    · rw [st] at x;exact g.inside _ _ fit₀ p x
  · rw [pair];exact g.extent 0 1888 (by change _ ≤ 2264;decide)
  · rw [ot];exact g.extent _ _ fit₄
  · rw [pt];exact g.extent _ _ fit₃
  · rw [sc];exact g.extent _ _ fit₂
  · rw [st,ot];exact g.separate 0 1880 _ _ (by decide) fit₄
  · rw [st,pt];exact g.separate 0 1880 _ _ (by decide) fit₃
  · rw [st,sc];exact g.separate 0 1880 _ _ (by decide) fit₂
  · rw [ot,ln];exact fun p x => g.separate 1880 8 _ _ (by decide) fit₄ p x.symm
  · rw [ot,pt];exact fun p x => g.separate 1920 144 _ _ (by decide) fit₄ p x.symm
  · rw [ot,sc];exact fun p x => g.separate 1888 32 _ _ (by decide) fit₄ p x.symm
  · rw [st];exact fun p x => res.stackRead p (g.inside _ _ fit₀ p x)
  · rw [st];exact fun p x => res.stackWrite p (g.inside _ _ fit₀ p x)
  · rw [ln];exact fun p x => res.stackRead p (g.inside _ _ fit₁ p x)
  · rw [pt];exact fun p x => res.stackRead p (g.inside _ _ fit₃ p x)
  · rw [sc];exact fun p x => res.stackRead p (g.inside _ _ fit₂ p x)
  · rw [ot];exact fun p x => res.stackWrite p (g.inside _ _ fit₄ p x)
  · rw [h.stack]
    have room : 8 ≤ (layoutAt s).low.toNat := by
      change 8 ≤ (s.regs.get .rsp - 376#64).toNat
      bv_omega
    rw [BitVec.toNat_sub_of_le (by bv_omega)]
    change ((layoutAt s).low.toNat - 8) % 16 = 8
    omega
  · rw [h.result,BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64)]
    change ((layoutAt s).low.toNat+176)%8 = 0
    omega
  · rw [h.link];exact ret

end Crypto.BlsG1Mul.Standard.X86_64.ADX
