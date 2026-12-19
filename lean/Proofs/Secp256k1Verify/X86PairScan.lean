import Proofs.Secp256k1Verify.X86ReadScan
import Proofs.Secp256k1Verify.X86TestScan
import Proofs.Secp256k1Verify.X86SaveScan

namespace Crypto.Secp256k1.Verify.X86_64
open X86
open Crypto.X86_64 (byteView byteView_write64)
open Crypto.Baseline (Authority)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.ChaCha20.X86_64 renaming execute → runOps
open ECDH.X86_64 (parentTrace observes DataGrants trace_append data_grants_append)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Poly1305.X86_64 (DataPermitted execute_append)
open Crypto.Secp256k1.PublicKey (limbOr limbOr_zero orderWords orderWords_value)
open Sign (order)
open Crypto.P256.PointLoad.X86_64 (limbs)
open Sign.X86_64 (storeWords store_public store_effect reduction reduction_public reduction_effect Allowed store_grants reduction_grants)
open Crypto.Kzg.FrFromDigest (digestAt digestValue digest_words_value)

attribute [local irreducible] runOps parentTrace
variable {base a b d} {s t : Cpu} {q : PointMul.Point}

theorem Scan.pair_readR (h : Scan base a d q 0 59 s) (g : Scan base b d q 0 59 t) :
    ∃ v w ev, Walk base a s ev v 8 ∧ Walk base b t ev w 8 ∧
      Scan base a d q 0 86 v ∧
      Scan base b d q 0 86 w ∧
      (limbs v).value = d.r ∧ (limbs w).value = d.r := by
  obtain ⟨p,h₁,x₁⟩ := h.readR
  obtain ⟨l,g₁,x₂⟩ := g.readR
  have eq : (parentTrace (loadInput .firstHalf) s) = (parentTrace (loadInput .firstHalf) t) := by
    exact input_public .firstHalf (h.pc.trans g.pc.symm) (h.signature.trans g.signature.symm) h.live g.live
  refine ⟨_,_,_,p,?_,h₁,g₁,x₁,x₂⟩
  rw [eq]
  exact l

theorem Scan.pair_zeroR (h : Scan base a d q 0 86 s) (g : Scan base b d q 0 86 t)
     (x₀ : (limbs s).value = d.r) (y₀ : (limbs t).value = d.r) :
    ∃ v w ev, Walk base a s ev v 5 ∧ Walk base b t ev w 5 ∧
      Scan base a d q 0 (if d.r = 0 then 1107 else 104) v ∧
      Scan base b d q 0 (if d.r = 0 then 1107 else 104) w ∧
      (limbs v).value = d.r ∧ (limbs w).value = d.r := by
  obtain ⟨p,h₁,x₁⟩ := h.test_zeroR x₀
  obtain ⟨l,g₁,x₂⟩ := g.test_zeroR y₀
  have eq : (parentTrace (zeroGate true) s) = (parentTrace (zeroGate true) t) := by
    exact zeroGate_public true (h.pc.trans g.pc.symm) h.live g.live
  refine ⟨_,_,_,p,?_,h₁,g₁,x₁,x₂⟩
  rw [eq]
  exact l

theorem Scan.pair_boundR (h : Scan base a d q 0 104 s) (g : Scan base b d q 0 104 t)
     (x₀ : (limbs s).value = d.r) (y₀ : (limbs t).value = d.r) :
    ∃ v w ev, Walk base a s ev v 9 ∧ Walk base b t ev w 9 ∧
      Scan base a d q 0 (if d.r < order then 137 else 1107) v ∧
      Scan base b d q 0 (if d.r < order then 137 else 1107) w ∧
      (limbs v).value = d.r ∧ (limbs w).value = d.r := by
  obtain ⟨p,h₁,x₁⟩ := h.test_boundR x₀
  obtain ⟨l,g₁,x₂⟩ := g.test_boundR y₀
  have eq : (parentTrace boundR s) = (parentTrace boundR t) := by
    exact boundR_public (h.pc.trans g.pc.symm) h.live g.live (h.pool.trans g.pool.symm)
  refine ⟨_,_,_,p,?_,h₁,g₁,x₁,x₂⟩
  rw [eq]
  exact l

theorem Scan.pair_saveR (h : Scan base a d q 0 137 s) (g : Scan base b d q 0 137 t)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (x₀ : (limbs s).value = d.r) (y₀ : (limbs t).value = d.r) :
    ∃ v w ev, Walk base a s ev v 4 ∧ Walk base b t ev w 4 ∧
      Scan base a d q 1 169 v ∧
      Scan base b d q 1 169 w := by
  obtain ⟨p,h₁⟩ := h.saveR x₀
  obtain ⟨l,g₁⟩ := g.saveR y₀
  have eq : (parentTrace (storeWords 544) s) = (parentTrace (storeWords 544) t) := by
    exact store_public 544 (h.pc.trans g.pc.symm) sp h.live g.live
  refine ⟨_,_,_,p,?_,h₁,g₁⟩
  rw [eq]
  exact l

theorem Scan.pair_readS (h : Scan base a d q 1 169 s) (g : Scan base b d q 1 169 t) :
    ∃ v w ev, Walk base a s ev v 8 ∧ Walk base b t ev w 8 ∧
      Scan base a d q 1 197 v ∧
      Scan base b d q 1 197 w ∧
      (limbs v).value = d.z ∧ (limbs w).value = d.z := by
  obtain ⟨p,h₁,x₁⟩ := h.readS
  obtain ⟨l,g₁,x₂⟩ := g.readS
  have eq : (parentTrace (loadInput .secondHalf) s) = (parentTrace (loadInput .secondHalf) t) := by
    exact input_public .secondHalf (h.pc.trans g.pc.symm) (h.signature.trans g.signature.symm) h.live g.live
  refine ⟨_,_,_,p,?_,h₁,g₁,x₁,x₂⟩
  rw [eq]
  exact l

theorem Scan.pair_zeroS (h : Scan base a d q 1 197 s) (g : Scan base b d q 1 197 t)
     (x₀ : (limbs s).value = d.z) (y₀ : (limbs t).value = d.z) :
    ∃ v w ev, Walk base a s ev v 5 ∧ Walk base b t ev w 5 ∧
      Scan base a d q 1 (if d.z = 0 then 1107 else 215) v ∧
      Scan base b d q 1 (if d.z = 0 then 1107 else 215) w ∧
      (limbs v).value = d.z ∧ (limbs w).value = d.z := by
  obtain ⟨p,h₁,x₁⟩ := h.test_zeroS x₀
  obtain ⟨l,g₁,x₂⟩ := g.test_zeroS y₀
  have eq : (parentTrace (zeroGate false) s) = (parentTrace (zeroGate false) t) := by
    exact zeroGate_public false (h.pc.trans g.pc.symm) h.live g.live
  refine ⟨_,_,_,p,?_,h₁,g₁,x₁,x₂⟩
  rw [eq]
  exact l

theorem Scan.pair_boundS (h : Scan base a d q 1 215 s) (g : Scan base b d q 1 215 t)
     (x₀ : (limbs s).value = d.z) (y₀ : (limbs t).value = d.z) :
    ∃ v w ev, Walk base a s ev v 10 ∧ Walk base b t ev w 10 ∧
      Scan base a d q 1 (if order / 2 < d.z then 1107 else 255) v ∧
      Scan base b d q 1 (if order / 2 < d.z then 1107 else 255) w ∧
      (limbs v).value = d.z ∧ (limbs w).value = d.z := by
  obtain ⟨p,h₁,x₁⟩ := h.test_boundS x₀
  obtain ⟨l,g₁,x₂⟩ := g.test_boundS y₀
  have eq : (parentTrace boundS s) = (parentTrace boundS t) := by
    exact boundS_public (h.pc.trans g.pc.symm) h.live g.live
  refine ⟨_,_,_,p,?_,h₁,g₁,x₁,x₂⟩
  rw [eq]
  exact l

theorem Scan.pair_saveS (h : Scan base a d q 1 255 s) (g : Scan base b d q 1 255 t)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (x₀ : (limbs s).value = d.z) (y₀ : (limbs t).value = d.z) :
    ∃ v w ev, Walk base a s ev v 4 ∧ Walk base b t ev w 4 ∧
      Scan base a d q 2 287 v ∧
      Scan base b d q 2 287 w := by
  obtain ⟨p,h₁⟩ := h.saveS x₀
  obtain ⟨l,g₁⟩ := g.saveS y₀
  have eq : (parentTrace (storeWords 576) s) = (parentTrace (storeWords 576) t) := by
    exact store_public 576 (h.pc.trans g.pc.symm) sp h.live g.live
  refine ⟨_,_,_,p,?_,h₁,g₁⟩
  rw [eq]
  exact l

theorem Scan.pair_readE (h : Scan base a d q 2 287 s) (g : Scan base b d q 2 287 t) :
    ∃ v w ev, Walk base a s ev v 8 ∧ Walk base b t ev w 8 ∧
      Scan base a d q 2 315 v ∧
      Scan base b d q 2 315 w ∧
      (limbs v).value = d.e ∧ (limbs w).value = d.e := by
  obtain ⟨p,h₁,x₁⟩ := h.readE
  obtain ⟨l,g₁,x₂⟩ := g.readE
  have eq : (parentTrace (loadInput .digest) s) = (parentTrace (loadInput .digest) t) := by
    exact input_public .digest (h.pc.trans g.pc.symm) (h.digest.trans g.digest.symm) h.live g.live
  refine ⟨_,_,_,p,?_,h₁,g₁,x₁,x₂⟩
  rw [eq]
  exact l

theorem Scan.pair_reduceE (h : Scan base a d q 2 315 s) (g : Scan base b d q 2 315 t)
     (x₀ : (limbs s).value = d.e) (y₀ : (limbs t).value = d.e) :
    ∃ v w ev, Walk base a s ev v 12 ∧ Walk base b t ev w 12 ∧
      Scan base a d q 2 358 v ∧
      Scan base b d q 2 358 w ∧
      (limbs v).value = d.e % order ∧ (limbs w).value = d.e % order := by
  obtain ⟨p,h₁,x₁⟩ := h.reduceE x₀
  obtain ⟨l,g₁,x₂⟩ := g.reduceE y₀
  have eq : (parentTrace reduction s) = (parentTrace reduction t) := by
    exact reduction_public (h.pc.trans g.pc.symm) (h.pool.trans g.pool.symm) h.live g.live
  refine ⟨_,_,_,p,?_,h₁,g₁,x₁,x₂⟩
  rw [eq]
  exact l

theorem Scan.pair_saveE (h : Scan base a d q 2 358 s) (g : Scan base b d q 2 358 t)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (x₀ : (limbs s).value = d.e % order) (y₀ : (limbs t).value = d.e % order) :
    ∃ v w ev, Walk base a s ev v 4 ∧ Walk base b t ev w 4 ∧
      Scan base a d q 3 390 v ∧
      Scan base b d q 3 390 w := by
  obtain ⟨p,h₁⟩ := h.saveE x₀
  obtain ⟨l,g₁⟩ := g.saveE y₀
  have eq : (parentTrace (storeWords 608) s) = (parentTrace (storeWords 608) t) := by
    exact store_public 608 (h.pc.trans g.pc.symm) sp h.live g.live
  refine ⟨_,_,_,p,?_,h₁,g₁⟩
  rw [eq]
  exact l

end Crypto.Secp256k1.Verify.X86_64
