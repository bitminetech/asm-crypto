import Proofs.BlsEthAggregatePubkeys.X86ADXShift

namespace Crypto.BlsEthAggregatePubkeys.X86_64.ADX
open X86 Crypto.Baseline
open Crypto.BlsG1Compress.X86_64.ADX (affineEntry skIndex SkData constantsMember imageMember)
open Crypto.BlsG1Mul.Standard.X86_64.ADX (literalAt)
open Crypto.BlsSecretKey.X86_64 (tableRegion codeRegion)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsG1Mul.Standard.X86_64 (clippedAuthority)
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

open Crypto.BlsSkToPk.X86_64.ADX (point_read)

variable {base : Val} {a : Authority} {s t : Cpu}

def compressStatic (base : Val) (s : Cpu) (p : Val) :=
  imageMember (compressBase base) (skIndex (compressBase base) s) p ∨
    constantsMember (compressBase base) (skIndex (compressBase base) s) p

theorem static_shared (base : Val) (s : Cpu) (p : Val) (h : compressStatic base s p) :
    (scopeAt true base s).shared p := by
  rcases h with ⟨i,x⟩|x
  · exact .inl ⟨.inr (.inr i),x⟩
  · exact .inr (.inl x)

theorem parts (r : Resources true base a s) (h : AtCompress base s t) :
    BlsG1Compress.X86_64.ADX.frame t = (layoutAt s).part 1616 1384 ∧
    BlsG1Compress.X86_64.ADX.incoming t = linkSlot s ∧
    BlsG1Compress.X86_64.ADX.input t = (layoutAt s).part 3008 144 ∧
    BlsG1Compress.X86_64.ADX.output t = output s := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [BlsG1Compress.X86_64.ADX.frame,BlsG1Compress.X86_64.ADX.stack,h.stack]
    unfold Stack.part Stack.area Stack.bytes Stack.low layoutAt Crypto.HMACSHA256.stackRegion
      Crypto.HMACSHA256.regionSlice
    congr 1
    bv_omega
  · rw [BlsG1Compress.X86_64.ADX.incoming,BlsG1Compress.X86_64.ADX.stack,h.stack,link_eq]
  · rw [BlsG1Compress.X86_64.ADX.input,h.input]
    exact (layoutAt s).accumulator_eq.symm
  · rw [BlsG1Compress.X86_64.ADX.output,h.output];rfl

theorem sameIndex (r : Resources true base a s) (h : AtCompress base s t) :
    (affineEntry t).rip = (index true base s).rip :=
  (BlsG1Compress.X86_64.ADX.sk_affine h.pc h.live ((BlsG1Compress.X86_64.ADX.SkData.childCanonical r.compression) .affine)).trans
    (BlsG1Compress.X86_64.ADX.sk_affine (s := skIndex (compressBase base) s) rfl rfl
      ((BlsG1Compress.X86_64.ADX.SkData.childCanonical r.compression) .affine)).symm

open Crypto.BlsG1Compress.X86_64.ADX (Caller sk_affine sk_address sk_constants)

theorem no_write (r : Resources true base a s) (h : AtCompress base s t)
    (p : Val) (owned : (BlsG1Compress.X86_64.ADX.scope (compressBase base) t).exclusive p)
    (shared : (scopeAt true base s).shared p) : False := by
  have parts := parts r h
  rcases owned with x|x
  · rw [parts.2.2.2] at x;exact r.outputAway p x (.inl shared)
  · rw [parts.1] at x
    exact r.stackAway p (r.good.inside 1616 1384 (by change _ ≤ 3208;decide) p x) shared

def compressionCaller (r : Resources true base a s) (h : AtCompress base s t)
    : Caller (compressBase base) := by
  let b := compressBase base
  have k := BlsG1Compress.X86_64.ADX.SkData.shift_public r.compression h (fun p x y => r.stackAway p y (static_shared base s p x))
  have u := parts r h
  have eq : (affineEntry t).rip = (affineEntry (skIndex b t)).rip :=
    (sk_affine h.pc h.live (k.childCanonical .affine)).trans
      (sk_affine (s := skIndex b t) rfl rfl (k.childCanonical .affine)).symm
  have ft : 1616+1384 ≤ (layoutAt s).bytes := by change _ ≤ 3208;decide
  have pt : 3008+144 ≤ (layoutAt s).bytes := by change _ ≤ 3208;decide
  have rt : 3000+8 ≤ (layoutAt s).bytes := by change _ ≤ 3208;decide
  have room : 3208 ≤ (s.regs.get .rsp).toNat := r.good.room
  have low : (layoutAt s).low.toNat % 16 = 0 ∧ 3008 ≤ (layoutAt s).low.toNat := by
    have al := r.align
    change (s.regs.get .rsp - 200#64).toNat % 16 = 0 ∧ 3008 ≤ (s.regs.get .rsp - 200#64).toNat
    rw [BitVec.toNat_sub_of_le (by bv_omega)]
    change ((s.regs.get .rsp).toNat-200)%16 = 0 ∧ 3008 ≤ (s.regs.get .rsp).toNat-200
    omega
  have shared := sameIndex r h
  change (affineEntry t).rip = (affineEntry (skIndex (compressBase base) s)).rip at shared
  have read := r.stackRead
  refine {
    cpu := t, authority := a, atEntry := h.pc, live := h.live, stackAlign := ?_,alignedInput := ?_
    alignedOutput := by rw [u.2.2.2];exact r.alignOutput
    stackAvailable := ?_
    validInput := by rw [u.2.2.1];exact r.good.extent _ _ pt
    validOutput := by rw [u.2.2.2];exact r.validOutput
    validReturn := by rw [u.2.1];exact r.good.extent _ _ rt
    validCode := ?_
    inputOutput := ?_, stackInput := ?_,stackOutput := ?_,returnOutput := ?_
    noCodeWrite := ?_,noConstantWrite := ?_
    loaded := ?_,codeRights := ?_
    returnCanonical := by rw [BlsG1Compress.X86_64.ADX.stack,h.link];exact (r.rights.code 47 (by decide +kernel)).1
    childCanonical := k.childCanonical
    readInput := by rw [u.2.2.1];exact fun p x => read p (r.good.inside _ _ pt p x)
    readOutput := by rw [u.2.2.2];exact r.readOutput
    writeOutput := by rw [u.2.2.2];exact r.writeOutput
    readFrame := by rw [u.1];exact fun p x => read p (r.good.inside _ _ ft p x)
    writeFrame := by rw [u.1];exact fun p x => r.stackWrite p (r.good.inside _ _ ft p x)
    readReturn := by rw [u.2.1];exact fun p x => read p (r.good.inside _ _ rt p x)
    readConstants := ?_
    canonical := by rw [point_read];exact h.valid
    affineConstants := k.affineConstants,signValid := k.signValid,signAligned := k.signAligned,signModulus := k.signModulus }
  · rw [BlsG1Compress.X86_64.ADX.stack,h.stack,BitVec.toNat_sub_of_le (by bv_omega)]
    change ((layoutAt s).low.toNat - 8)%16 = 8
    omega
  · change (t.regs.get .rdi).toNat % 8 = 0
    rw [h.input]
    omega
  · rw [BlsG1Compress.X86_64.ADX.stack,h.stack,BitVec.toNat_sub_of_le (by bv_omega)]
    change 1384 ≤ (layoutAt s).low.toNat-8
    omega
  · intro i
    rw [BlsG1Compress.X86_64.ADX.imageRegion,sk_address eq i];exact k.validCode i
  · rw [u.2.2.1,u.2.2.2]
    exact fun p x => r.outputAway p x.2 (.inr (r.good.inside _ _ pt p x.1))
  · rw [u.1,u.2.2.1];exact r.good.separate 1616 1384 _ _ (by decide) pt
  · rw [u.1,u.2.2.2]
    exact fun p x => r.outputAway p x.2 (.inr (r.good.inside _ _ ft p x.1))
  · rw [u.2.1,u.2.2.2]
    exact fun p x => r.outputAway p x.2 (.inr (r.good.inside _ _ rt p x.1))
  · rintro p hit ⟨i,z⟩
    rw [BlsG1Compress.X86_64.ADX.imageRegion,sk_address shared i] at z
    exact no_write r h p hit (static_shared base s p (.inl ⟨i,z⟩))
  · intro p hit z
    rw [sk_constants shared p] at z
    exact no_write r h p hit (static_shared base s p (.inr z))
  · intro i;rw [sk_address eq i];exact k.loaded i
  · intro i;rw [sk_address eq i];exact k.codeRights i
  · intro p hit;rw [sk_constants eq p] at hit;exact k.readConstants p hit

end Crypto.BlsEthAggregatePubkeys.X86_64.ADX
