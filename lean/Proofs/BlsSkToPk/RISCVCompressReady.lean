import Proofs.BlsSkToPk.RISCVResources

namespace Crypto.BlsSkToPk.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.Linked (Loaded Replay)
open Crypto.BlsG1Mul.Standard.RISCV64 (ImageGrants images_public entryLiteral EntryLiteral
  EntryChildCode activeStack doubleAnchor addAnchor double_placement add_placement savedArea)
open Crypto.ARM64.Imported (caller_region_contains_offset)

set_option maxRecDepth 18000
set_option maxHeartbeats 4600000



open Crypto.BlsG1Mul.Standard.RISCV64 (EntryOutput addBase)
open Crypto.BlsG1Add.Standard.RISCV64 (extent poolRegion oneRegion)
open Crypto.BlsG1Double (pointRegion)
open Crypto.ARM64.Imported (caller_region_write)
open Crypto.RISCV64 (Access)

open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.BlsSkToPk.Image (riscvInstructions)
open Crypto.BlsG1Mul.Standard.RISCV64 (EntryResources)


open Crypto.RISCV64.SailPort (RAMWindow)
open Crypto.BlsFpPow.RISCV64 (Window)
open Crypto.BlsG1Compress.RISCV64 (SkData codeMember constantsMember)
open Crypto.Baseline (BorrowScope Region)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsG1Mul.Standard.RISCV64 (codeBytes)


open Crypto.BlsG1Compress.RISCV64 (Caller sk_constants sk_address)
variable {s t : CPU}

theorem no_write (r : Resources s) (h : AtCompress s t) (p : Addr)
    (owned : (BlsG1Compress.RISCV64.scope (compressBase s.pc) t).exclusive p)
    (shared : (scopeAt s).shared p) : False := by
  rcases owned with x|x
  · rw [h.parts.2.2] at x;exact r.outputAway p x (.inl shared)
  · rw [h.parts.1] at x
    exact r.stackAway p (r.good.inside 448 1600 (by change _ ≤ 2480;decide) p x) shared

def compressionCaller (r : Resources s) (h : AtCompress s t) (ok : accepted (key s) = true)
    {e} (run : Replay (imagesAt s) s e t) : Caller (compressBase s.pc) := by
  have k := r.compression.shift h run (fun p x y => r.stackAway p y (static_shared s p x))
  have ft : 448+1600 ≤ (layoutAt s).bytes := by change _ ≤ 2480;decide
  have pt : 2224+144 ≤ (layoutAt s).bytes := by change _ ≤ 2480;decide
  have room : 2480 ≤ (s.reg 2#5).toNat := r.good.room
  have low : (layoutAt s).low.toNat % 16 = 0 ∧ 2048 ≤ (layoutAt s).low.toNat := by
    have al := r.start.parser.aligned
    change (s.reg 2#5 - 432#64).toNat % 16 = 0 ∧ 2048 ≤ (s.reg 2#5 - 432#64).toNat
    rw [BitVec.toNat_sub_of_le (by bv_omega)]
    change ((s.reg 2#5).toNat-432)%16 = 0 ∧ 2048 ≤ (s.reg 2#5).toNat-432
    omega
  have read (p) (x : (layoutAt s).area.Contains p) := keep_read run p (r.start.stackRead p x)
  have write (p) (x : (layoutAt s).area.Contains p) := keep_write run p (r.start.parser.stackWrite p x)
  refine {
    cpu := t,atEntry := h.pc,alignedReturn := ?_,alignedStack := by rw [h.stack];exact low.1
    stackAvailable := by rw [h.stack];omega
    stackRAM := by rw [h.parts.1];exact r.stackRAM
    inputWindow := ?_,outputWindow := by rw [h.parts.2.2];exact r.out
    disjoint := ?_,stackInput := ?_,stackOutput := ?_
    noCodeWrite := ?_,noConstantWrite := ?_,validCode := k.validCode
    loaded := k.loaded,placement := k.placement,codeAligned := k.codeAligned
    readInput := by rw [h.parts.2.1];exact fun p x => read p (r.good.inside _ _ pt p x)
    readOutput := by rw [h.parts.2.2];exact fun p x => keep_read run p (r.readOutput p x)
    writeOutput := by rw [h.parts.2.2];exact fun p x => keep_write run p (r.writeOutput p x)
    readFrame := by rw [h.parts.1];exact fun p x => read p (r.good.inside _ _ ft p x)
    writeFrame := by rw [h.parts.1];exact fun p x => write p (r.good.inside _ _ ft p x)
    readConstants := k.readConstants
    canonical := by rw [point_read];exact (compress_product h.value ok).1
    affineConstants := k.affineConstants,signWindow := k.signWindow,signModulus := k.signModulus,signInverse := k.signInverse }
  · rw [h.link,BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64)]
    have x := r.start.rights.align
    change (s.pc.toNat+130)%2 = 0
    omega
  · refine ⟨by rw [h.parts.2.1];exact r.good.extent _ _ pt,?_,by rw [h.parts.2.1];exact r.resultRAM⟩
    change (t.reg 10#5).toNat % 8 = 0
    rw [h.input,BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64)]
    change ((layoutAt s).low.toNat+176)%8 = 0
    omega
  · rw [h.parts.2.1,h.parts.2.2]
    exact fun p x => r.outputAway p x.2 (.inr (r.good.inside _ _ pt p x.1))
  · rw [h.parts.1,h.parts.2.1];exact r.good.separate 448 1600 _ _ (by decide) pt
  · rw [h.parts.1,h.parts.2.2]
    exact fun p x => r.outputAway p x.2 (.inr (r.good.inside _ _ ft p x.1))
  · rintro p hit ⟨i,z⟩
    rw [BlsG1Compress.RISCV64.codeArea,sk_address _ s t i] at z
    exact no_write r h p hit (static_shared s p (.inl ⟨i,z⟩))
  · intro p hit z
    rw [sk_constants _ s t p] at z
    exact no_write r h p hit (static_shared s p (.inr z))

end Crypto.BlsSkToPk.RISCV64
