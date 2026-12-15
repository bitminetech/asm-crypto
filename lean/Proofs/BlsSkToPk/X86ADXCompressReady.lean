import Proofs.BlsSkToPk.X86ADXResources

namespace Crypto.BlsSkToPk.X86_64.ADX
open X86 Crypto.Baseline
open Crypto.BlsG1Compress.X86_64.ADX (affineEntry skIndex SkData constantsMember imageMember)
open Crypto.BlsG1Mul.Standard.X86_64.ADX (literalAt)
open Crypto.BlsSecretKey.X86_64 (tableRegion codeRegion)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsG1Mul.Standard.X86_64 (clippedAuthority)
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000


open Crypto.BlsG1Compress.X86_64.ADX (Caller sk_affine sk_address sk_constants)
variable {base : Val} {a : Authority} {s t : Cpu}

theorem no_write (r : Resources base a s) (h : AtCompress base s t)
    (p : Val) (owned : (BlsG1Compress.X86_64.ADX.scope (compressBase base) t).exclusive p)
    (shared : (scopeAt base s).shared p) : False := by
  have parts := r.parts h
  rcases owned with x|x
  · rw [parts.2.2.2] at x;exact r.outputAway p x (.inl shared)
  · rw [parts.1] at x
    exact r.stackAway p (r.good.inside 496 1384 (by change _ ≤ 2264;decide) p x) shared

def compressionCaller (r : Resources base a s) (h : AtCompress base s t)
    (ok : accepted (key s) = true) : Caller (compressBase base) := by
  let b := compressBase base
  have k := r.compression.shift h (fun p x y => r.stackAway p y (static_shared base s p x))
  have u := r.parts h
  have eq : (affineEntry t).rip = (affineEntry (skIndex b t)).rip :=
    (sk_affine h.pc h.live (k.childCanonical .affine)).trans
      (sk_affine (s := skIndex b t) rfl rfl (k.childCanonical .affine)).symm
  have ft : 496+1384 ≤ (layoutAt s).bytes := by change _ ≤ 2264;decide
  have pt : 2064+144 ≤ (layoutAt s).bytes := by change _ ≤ 2264;decide
  have rt : 1880+8 ≤ (layoutAt s).bytes := by change _ ≤ 2264;decide
  have room : 2264 ≤ (s.regs.get .rsp).toNat := r.good.room
  have low : (layoutAt s).low.toNat % 16 = 0 ∧ 1888 ≤ (layoutAt s).low.toNat := by
    have al := r.mul.start.parser.align
    change (s.regs.get .rsp - 376#64).toNat % 16 = 0 ∧ 1888 ≤ (s.regs.get .rsp - 376#64).toNat
    rw [BitVec.toNat_sub_of_le (by bv_omega)]
    change ((s.regs.get .rsp).toNat-376)%16 = 0 ∧ 1888 ≤ (s.regs.get .rsp).toNat-376
    omega
  have shared := sameIndex r h
  change (affineEntry t).rip = (affineEntry (skIndex (compressBase base) s)).rip at shared
  have read := r.mul.start.parser.stackRead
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
    returnCanonical := by rw [BlsG1Compress.X86_64.ADX.stack,h.link];exact (r.mul.start.rights.code 328 (by decide +kernel)).1
    childCanonical := k.childCanonical
    readInput := by rw [u.2.2.1];exact fun p x => read p (r.good.inside _ _ pt p x)
    readOutput := by rw [u.2.2.2];exact r.readOutput
    writeOutput := by rw [u.2.2.2];exact r.writeOutput
    readFrame := by rw [u.1];exact fun p x => read p (r.good.inside _ _ ft p x)
    writeFrame := by rw [u.1];exact fun p x => r.mul.start.parser.stackWrite p (r.good.inside _ _ ft p x)
    readReturn := by rw [u.2.1];exact fun p x => read p (r.good.inside _ _ rt p x)
    readConstants := ?_
    canonical := by rw [point_read];exact (compress_product h.value ok).1
    affineConstants := k.affineConstants,signValid := k.signValid,signAligned := k.signAligned,signModulus := k.signModulus }
  · rw [BlsG1Compress.X86_64.ADX.stack,h.stack,BitVec.toNat_sub_of_le (by bv_omega)]
    change ((layoutAt s).low.toNat - 8)%16 = 8
    omega
  · change (t.regs.get .rdi).toNat % 8 = 0
    rw [h.input,BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64)]
    change ((layoutAt s).low.toNat + 176)%8 = 0
    omega
  · rw [BlsG1Compress.X86_64.ADX.stack,h.stack,BitVec.toNat_sub_of_le (by bv_omega)]
    change 1384 ≤ (layoutAt s).low.toNat-8
    omega
  · intro i
    rw [BlsG1Compress.X86_64.ADX.imageRegion,sk_address eq i];exact k.validCode i
  · rw [u.2.2.1,u.2.2.2]
    exact fun p x => r.outputAway p x.2 (.inr (r.good.inside _ _ pt p x.1))
  · rw [u.1,u.2.2.1];exact r.good.separate 496 1384 _ _ (by decide) pt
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

end Crypto.BlsSkToPk.X86_64.ADX
