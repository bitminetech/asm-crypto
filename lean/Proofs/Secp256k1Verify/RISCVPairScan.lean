import Proofs.Secp256k1Verify.RISCVReadScan
import Proofs.Secp256k1Verify.RISCVTestScan
import Proofs.Secp256k1Verify.RISCVSaveScan

namespace Crypto.Secp256k1.Verify.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Crypto.RISCV64 (Access Addr Reg)
open Crypto.RISCV64.Linked (Replay fragment_replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.X25519.Invert.RISCV64 (Op scalar DataGrants observations observations_append dataGrants_append)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps
open Sign.RISCV64 (run_append)
open Crypto.Secp256k1.PublicKey (limbOr limbOr_zero orderWords orderWords_value)
open Sign (order)
open Sign.RISCV64 (scalarWords wordsAt)
open Sign.RISCV64 (storeWords store_public store_effect reduction reduction_public reduction_effect Readable store_grants reduction_grants)
open Crypto.Kzg.FrFromDigest (digestAt digestValue digest_words_value)

attribute [local irreducible] runOps observations
variable {base d} {s t : CPU} {q : PointMul.Point}

theorem Scan.pair_readR (h : Scan base d q 0 86 s) (g : Scan base d q 0 86 t) :
    ∃ v w ev, Walk base s ev v 88 ∧ Walk base t ev w 88 ∧
      Scan base d q 0 382 v ∧
      Scan base d q 0 382 w ∧
      (scalarWords v).value = d.r ∧ (scalarWords w).value = d.r := by
  obtain ⟨p,h₁,x₁⟩ := h.readR
  obtain ⟨l,g₁,x₂⟩ := g.readR
  have eq : (observations (loadInput .firstHalf) s) = (observations (loadInput .firstHalf) t) := by
    exact input_public .firstHalf (h.pc.trans g.pc.symm) (h.signature.trans g.signature.symm)
  refine ⟨_,_,_,p,?_,h₁,g₁,x₁,x₂⟩
  rw [eq]
  exact l

theorem Scan.pair_zeroR (h : Scan base d q 0 382 s) (g : Scan base d q 0 382 t)
     (x₀ : (scalarWords s).value = d.r) (y₀ : (scalarWords t).value = d.r) :
    ∃ v w ev, Walk base s ev v 4 ∧ Walk base t ev w 4 ∧
      Scan base d q 0 (if d.r = 0 then 1806 else 398) v ∧
      Scan base d q 0 (if d.r = 0 then 1806 else 398) w ∧
      (scalarWords v).value = d.r ∧ (scalarWords w).value = d.r := by
  obtain ⟨p,h₁,x₁⟩ := h.test_zeroR x₀
  obtain ⟨l,g₁,x₂⟩ := g.test_zeroR y₀
  have eq : (observations (zeroGate true) s) = (observations (zeroGate true) t) := by
    exact zeroGate_public true (h.pc.trans g.pc.symm)
  refine ⟨_,_,_,p,?_,h₁,g₁,x₁,x₂⟩
  rw [eq]
  exact l

theorem Scan.pair_boundR (h : Scan base d q 0 398 s) (g : Scan base d q 0 398 t)
     (x₀ : (scalarWords s).value = d.r) (y₀ : (scalarWords t).value = d.r) :
    ∃ v w ev, Walk base s ev v 18 ∧ Walk base t ev w 18 ∧
      Scan base d q 0 (if d.r < order then 470 else 1806) v ∧
      Scan base d q 0 (if d.r < order then 470 else 1806) w ∧
      (scalarWords v).value = d.r ∧ (scalarWords w).value = d.r := by
  obtain ⟨p,h₁,x₁⟩ := h.test_boundR x₀
  obtain ⟨l,g₁,x₂⟩ := g.test_boundR y₀
  have eq : (observations boundR s) = (observations boundR t) := by
    exact boundR_public (h.pc.trans g.pc.symm) (h.pool.trans g.pool.symm)
  refine ⟨_,_,_,p,?_,h₁,g₁,x₁,x₂⟩
  rw [eq]
  exact l

theorem Scan.pair_saveR (h : Scan base d q 0 470 s) (g : Scan base d q 0 470 t)
    (sp : s.reg 2 = t.reg 2) (x₀ : (scalarWords s).value = d.r) (y₀ : (scalarWords t).value = d.r) :
    ∃ v w ev, Walk base s ev v 4 ∧ Walk base t ev w 4 ∧
      Scan base d q 1 486 v ∧
      Scan base d q 1 486 w := by
  obtain ⟨p,h₁⟩ := h.saveR x₀
  obtain ⟨l,g₁⟩ := g.saveR y₀
  have eq : (observations (storeWords 544 4 4) s) = (observations (storeWords 544 4 4) t) := by
    exact store_public 544 4 4 (h.pc.trans g.pc.symm) sp
  refine ⟨_,_,_,p,?_,h₁,g₁⟩
  rw [eq]
  exact l

theorem Scan.pair_readS (h : Scan base d q 1 486 s) (g : Scan base d q 1 486 t) :
    ∃ v w ev, Walk base s ev v 88 ∧ Walk base t ev w 88 ∧
      Scan base d q 1 782 v ∧
      Scan base d q 1 782 w ∧
      (scalarWords v).value = d.z ∧ (scalarWords w).value = d.z := by
  obtain ⟨p,h₁,x₁⟩ := h.readS
  obtain ⟨l,g₁,x₂⟩ := g.readS
  have eq : (observations (loadInput .secondHalf) s) = (observations (loadInput .secondHalf) t) := by
    exact input_public .secondHalf (h.pc.trans g.pc.symm) (h.signature.trans g.signature.symm)
  refine ⟨_,_,_,p,?_,h₁,g₁,x₁,x₂⟩
  rw [eq]
  exact l

theorem Scan.pair_zeroS (h : Scan base d q 1 782 s) (g : Scan base d q 1 782 t)
     (x₀ : (scalarWords s).value = d.z) (y₀ : (scalarWords t).value = d.z) :
    ∃ v w ev, Walk base s ev v 4 ∧ Walk base t ev w 4 ∧
      Scan base d q 1 (if d.z = 0 then 1806 else 798) v ∧
      Scan base d q 1 (if d.z = 0 then 1806 else 798) w ∧
      (scalarWords v).value = d.z ∧ (scalarWords w).value = d.z := by
  obtain ⟨p,h₁,x₁⟩ := h.test_zeroS x₀
  obtain ⟨l,g₁,x₂⟩ := g.test_zeroS y₀
  have eq : (observations (zeroGate false) s) = (observations (zeroGate false) t) := by
    exact zeroGate_public false (h.pc.trans g.pc.symm)
  refine ⟨_,_,_,p,?_,h₁,g₁,x₁,x₂⟩
  rw [eq]
  exact l

theorem Scan.pair_boundS (h : Scan base d q 1 798 s) (g : Scan base d q 1 798 t)
     (x₀ : (scalarWords s).value = d.z) (y₀ : (scalarWords t).value = d.z) :
    ∃ v w ev, Walk base s ev v 20 ∧ Walk base t ev w 20 ∧
      Scan base d q 1 (if order / 2 < d.z then 1806 else 878) v ∧
      Scan base d q 1 (if order / 2 < d.z then 1806 else 878) w ∧
      (scalarWords v).value = d.z ∧ (scalarWords w).value = d.z := by
  obtain ⟨p,h₁,x₁⟩ := h.test_boundS x₀
  obtain ⟨l,g₁,x₂⟩ := g.test_boundS y₀
  have eq : (observations boundS s) = (observations boundS t) := by
    exact boundS_public (h.pc.trans g.pc.symm)
  refine ⟨_,_,_,p,?_,h₁,g₁,x₁,x₂⟩
  rw [eq]
  exact l

theorem Scan.pair_saveS (h : Scan base d q 1 878 s) (g : Scan base d q 1 878 t)
    (sp : s.reg 2 = t.reg 2) (x₀ : (scalarWords s).value = d.z) (y₀ : (scalarWords t).value = d.z) :
    ∃ v w ev, Walk base s ev v 4 ∧ Walk base t ev w 4 ∧
      Scan base d q 2 894 v ∧
      Scan base d q 2 894 w := by
  obtain ⟨p,h₁⟩ := h.saveS x₀
  obtain ⟨l,g₁⟩ := g.saveS y₀
  have eq : (observations (storeWords 576 4 4) s) = (observations (storeWords 576 4 4) t) := by
    exact store_public 576 4 4 (h.pc.trans g.pc.symm) sp
  refine ⟨_,_,_,p,?_,h₁,g₁⟩
  rw [eq]
  exact l

theorem Scan.pair_readE (h : Scan base d q 2 894 s) (g : Scan base d q 2 894 t) :
    ∃ v w ev, Walk base s ev v 88 ∧ Walk base t ev w 88 ∧
      Scan base d q 2 1190 v ∧
      Scan base d q 2 1190 w ∧
      (scalarWords v).value = d.e ∧ (scalarWords w).value = d.e := by
  obtain ⟨p,h₁,x₁⟩ := h.readE
  obtain ⟨l,g₁,x₂⟩ := g.readE
  have eq : (observations (loadInput .digest) s) = (observations (loadInput .digest) t) := by
    exact input_public .digest (h.pc.trans g.pc.symm) (h.digest.trans g.digest.symm)
  refine ⟨_,_,_,p,?_,h₁,g₁,x₁,x₂⟩
  rw [eq]
  exact l

theorem Scan.pair_reduceE (h : Scan base d q 2 1190 s) (g : Scan base d q 2 1190 t)
     (x₀ : (scalarWords s).value = d.e) (y₀ : (scalarWords t).value = d.e) :
    ∃ v w ev, Walk base s ev v 34 ∧ Walk base t ev w 34 ∧
      Scan base d q 2 1324 v ∧
      Scan base d q 2 1324 w ∧
      (scalarWords v).value = d.e % order ∧ (scalarWords w).value = d.e % order := by
  obtain ⟨p,h₁,x₁⟩ := h.reduceE x₀
  obtain ⟨l,g₁,x₂⟩ := g.reduceE y₀
  have eq : (observations reduction s) = (observations reduction t) := by
    exact reduction_public (h.pc.trans g.pc.symm) (h.pool.trans g.pool.symm)
  refine ⟨_,_,_,p,?_,h₁,g₁,x₁,x₂⟩
  rw [eq]
  exact l

theorem Scan.pair_saveE (h : Scan base d q 2 1324 s) (g : Scan base d q 2 1324 t)
    (sp : s.reg 2 = t.reg 2) (x₀ : (scalarWords s).value = d.e % order) (y₀ : (scalarWords t).value = d.e % order) :
    ∃ v w ev, Walk base s ev v 4 ∧ Walk base t ev w 4 ∧
      Scan base d q 3 1340 v ∧
      Scan base d q 3 1340 w := by
  obtain ⟨p,h₁⟩ := h.saveE x₀
  obtain ⟨l,g₁⟩ := g.saveE y₀
  have eq : (observations (storeWords 608 4 4) s) = (observations (storeWords 608 4 4) t) := by
    exact store_public 608 4 4 (h.pc.trans g.pc.symm) sp
  refine ⟨_,_,_,p,?_,h₁,g₁⟩
  rw [eq]
  exact l

end Crypto.Secp256k1.Verify.RISCV64
