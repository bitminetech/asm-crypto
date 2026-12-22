import Proofs.Secp256k1Verify.ARMReadScan
import Proofs.Secp256k1Verify.ARMTestScan
import Proofs.Secp256k1Verify.ARMSaveScan

namespace Crypto.Secp256k1.Verify.ARM64
open Arm64 (State)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Arm64
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)
open ECDH.ARM64 (run_append)
open Crypto.Secp256k1.PublicKey (limbOr limbOr_zero orderWords orderWords_value)
open Sign (order)
open Crypto.P256.PointLoad.ARM64 (limbs)
open Sign.ARM64 (storeWords store_public store_effect reduction reduction_public reduction_effect)
open Crypto.Kzg.FrFromDigest (digestAt digestValue digest_words_value)
open ECDH.ARM64 (Reads)
open Crypto.AES128CTR.ARM64 (PublicRegisters)

attribute [local irreducible] runDecoded decodedEvents
variable {base d} {s t : State} {q : PointMul.Point}

theorem Scan.pair_readR (h : Scan base d q 0 72 s) (g : Scan base d q 0 72 t)
    (sp : s.sp = t.sp) :
    ∃ v w ev, Walk base s ev v 6 ∧ Walk base t ev w 6 ∧
      Scan base d q 0 96 v ∧
      Scan base d q 0 96 w ∧
      (limbs v).value = d.r ∧ (limbs w).value = d.r := by
  obtain ⟨p,h₁,x₁⟩ := h.readR
  obtain ⟨l,g₁,x₂⟩ := g.readR
  have eq : (decodedEvents (loadInput .firstHalf) s) = (decodedEvents (loadInput .firstHalf) t) := by
    exact input_public .firstHalf ⟨(h.pc.trans g.pc.symm),sp,by intro j hj;obtain rfl := List.mem_singleton.mp hj;exact (h.signature.trans g.signature.symm)⟩
      h.live g.live
      (by change Reads s.mem (s.readReg64 .x21);rw [h.signature];exact h.grants.first)
      (by change Reads t.mem (t.readReg64 .x21);rw [g.signature];exact g.grants.first)
  refine ⟨_,_,_,p,?_,h₁,g₁,x₁,x₂⟩
  rw [eq]
  exact l

theorem Scan.pair_zeroR (h : Scan base d q 0 96 s) (g : Scan base d q 0 96 t)
    (sp : s.sp = t.sp) (x₀ : (limbs s).value = d.r) (y₀ : (limbs t).value = d.r) :
    ∃ v w ev, Walk base s ev v 4 ∧ Walk base t ev w 4 ∧
      Scan base d q 0 (if d.r = 0 then 760 else 112) v ∧
      Scan base d q 0 (if d.r = 0 then 760 else 112) w ∧
      (limbs v).value = d.r ∧ (limbs w).value = d.r := by
  obtain ⟨p,h₁,x₁⟩ := h.test_zeroR x₀
  obtain ⟨l,g₁,x₂⟩ := g.test_zeroR y₀
  have eq : (decodedEvents (zeroGate true) s) = (decodedEvents (zeroGate true) t) := by
    exact zeroGate_public true (h.pc.trans g.pc.symm) sp
      (h₁.pc.trans g₁.pc.symm)
  refine ⟨_,_,_,p,?_,h₁,g₁,x₁,x₂⟩
  rw [eq]
  exact l

theorem Scan.pair_boundR (h : Scan base d q 0 112 s) (g : Scan base d q 0 112 t)
    (sp : s.sp = t.sp) (x₀ : (limbs s).value = d.r) (y₀ : (limbs t).value = d.r) :
    ∃ v w ev, Walk base s ev v 7 ∧ Walk base t ev w 7 ∧
      Scan base d q 0 (if d.r < order then 140 else 760) v ∧
      Scan base d q 0 (if d.r < order then 140 else 760) w ∧
      (limbs v).value = d.r ∧ (limbs w).value = d.r := by
  obtain ⟨p,h₁,x₁⟩ := h.test_boundR x₀
  obtain ⟨l,g₁,x₂⟩ := g.test_boundR y₀
  have eq : (decodedEvents boundR s) = (decodedEvents boundR t) := by
    exact boundR_public (h.pc.trans g.pc.symm) sp (h.pool.trans g.pool.symm) h.ready g.ready
      (h₁.pc.trans g₁.pc.symm)
  refine ⟨_,_,_,p,?_,h₁,g₁,x₁,x₂⟩
  rw [eq]
  exact l

theorem Scan.pair_saveR (h : Scan base d q 0 140 s) (g : Scan base d q 0 140 t)
    (sp : s.sp = t.sp) (x₀ : (limbs s).value = d.r) (y₀ : (limbs t).value = d.r) :
    ∃ v w ev, Walk base s ev v 3 ∧ Walk base t ev w 3 ∧
      Scan base d q 1 152 v ∧
      Scan base d q 1 152 w := by
  obtain ⟨p,h₁⟩ := h.saveR x₀
  obtain ⟨l,g₁⟩ := g.saveR y₀
  have eq : (decodedEvents (storeWords 544) s) = (decodedEvents (storeWords 544) t) := by
    exact store_public 544 (h.pc.trans g.pc.symm) sp
      (h.context.write_slot 544 (by decide)) (g.context.write_slot 544 (by decide))
  refine ⟨_,_,_,p,?_,h₁,g₁⟩
  rw [eq]
  exact l

theorem Scan.pair_advanceSig (h : Scan base d q 1 152 s) (g : Scan base d q 1 152 t)
    (sp : s.sp = t.sp) :
    ∃ v w ev, Walk base s ev v 1 ∧ Walk base t ev w 1 ∧
      Scan base d q 1 156 v ∧
      Scan base d q 1 156 w ∧
      v.readReg64 .x15 = d.sig + 32#64 ∧ w.readReg64 .x15 = d.sig + 32#64 := by
  obtain ⟨p,h₁,x₁⟩ := h.do_advanceSig
  obtain ⟨l,g₁,x₂⟩ := g.do_advanceSig
  have eq : (decodedEvents advanceSig s) = (decodedEvents advanceSig t) := by
    exact advanceSig_public (h.pc.trans g.pc.symm) sp
  refine ⟨_,_,_,p,?_,h₁,g₁,x₁,x₂⟩
  rw [eq]
  exact l

theorem Scan.pair_readS (h : Scan base d q 1 156 s) (g : Scan base d q 1 156 t)
    (sp : s.sp = t.sp) (x₀ : s.readReg64 .x15 = d.sig + 32#64) (y₀ : t.readReg64 .x15 = d.sig + 32#64) :
    ∃ v w ev, Walk base s ev v 6 ∧ Walk base t ev w 6 ∧
      Scan base d q 1 180 v ∧
      Scan base d q 1 180 w ∧
      (limbs v).value = d.z ∧ (limbs w).value = d.z := by
  obtain ⟨p,h₁,x₁⟩ := h.readS x₀
  obtain ⟨l,g₁,x₂⟩ := g.readS y₀
  have eq : (decodedEvents (loadInput .secondHalf) s) = (decodedEvents (loadInput .secondHalf) t) := by
    exact input_public .secondHalf ⟨(h.pc.trans g.pc.symm),sp,by intro j hj;obtain rfl := List.mem_singleton.mp hj;exact (x₀.trans y₀.symm)⟩
      h.live g.live
      (by change Reads s.mem (s.readReg64 .x15);rw [x₀];exact h.grants.second)
      (by change Reads t.mem (t.readReg64 .x15);rw [y₀];exact g.grants.second)
  refine ⟨_,_,_,p,?_,h₁,g₁,x₁,x₂⟩
  rw [eq]
  exact l

theorem Scan.pair_zeroS (h : Scan base d q 1 180 s) (g : Scan base d q 1 180 t)
    (sp : s.sp = t.sp) (x₀ : (limbs s).value = d.z) (y₀ : (limbs t).value = d.z) :
    ∃ v w ev, Walk base s ev v 4 ∧ Walk base t ev w 4 ∧
      Scan base d q 1 (if d.z = 0 then 760 else 196) v ∧
      Scan base d q 1 (if d.z = 0 then 760 else 196) w ∧
      (limbs v).value = d.z ∧ (limbs w).value = d.z := by
  obtain ⟨p,h₁,x₁⟩ := h.test_zeroS x₀
  obtain ⟨l,g₁,x₂⟩ := g.test_zeroS y₀
  have eq : (decodedEvents (zeroGate false) s) = (decodedEvents (zeroGate false) t) := by
    exact zeroGate_public false (h.pc.trans g.pc.symm) sp
      (h₁.pc.trans g₁.pc.symm)
  refine ⟨_,_,_,p,?_,h₁,g₁,x₁,x₂⟩
  rw [eq]
  exact l

theorem Scan.pair_boundS (h : Scan base d q 1 196 s) (g : Scan base d q 1 196 t)
    (sp : s.sp = t.sp) (x₀ : (limbs s).value = d.z) (y₀ : (limbs t).value = d.z) :
    ∃ v w ev, Walk base s ev v 8 ∧ Walk base t ev w 8 ∧
      Scan base d q 1 (if order / 2 < d.z then 760 else 228) v ∧
      Scan base d q 1 (if order / 2 < d.z then 760 else 228) w ∧
      (limbs v).value = d.z ∧ (limbs w).value = d.z := by
  obtain ⟨p,h₁,x₁⟩ := h.test_boundS x₀
  obtain ⟨l,g₁,x₂⟩ := g.test_boundS y₀
  have eq : (decodedEvents boundS s) = (decodedEvents boundS t) := by
    exact boundS_public (h.pc.trans g.pc.symm) sp
      (by rw [h.pc,BitVec.add_assoc];have z := h.grants.table 432 (by decide) (by decide);rw [BitVec.add_assoc] at z;exact z)
      (by rw [g.pc,BitVec.add_assoc];have z := g.grants.table 432 (by decide) (by decide);rw [BitVec.add_assoc] at z;exact z)
      (h₁.pc.trans g₁.pc.symm)
  refine ⟨_,_,_,p,?_,h₁,g₁,x₁,x₂⟩
  rw [eq]
  exact l

theorem Scan.pair_saveS (h : Scan base d q 1 228 s) (g : Scan base d q 1 228 t)
    (sp : s.sp = t.sp) (x₀ : (limbs s).value = d.z) (y₀ : (limbs t).value = d.z) :
    ∃ v w ev, Walk base s ev v 3 ∧ Walk base t ev w 3 ∧
      Scan base d q 2 240 v ∧
      Scan base d q 2 240 w := by
  obtain ⟨p,h₁⟩ := h.saveS x₀
  obtain ⟨l,g₁⟩ := g.saveS y₀
  have eq : (decodedEvents (storeWords 576) s) = (decodedEvents (storeWords 576) t) := by
    exact store_public 576 (h.pc.trans g.pc.symm) sp
      (h.context.write_slot 576 (by decide)) (g.context.write_slot 576 (by decide))
  refine ⟨_,_,_,p,?_,h₁,g₁⟩
  rw [eq]
  exact l

theorem Scan.pair_readE (h : Scan base d q 2 240 s) (g : Scan base d q 2 240 t)
    (sp : s.sp = t.sp) :
    ∃ v w ev, Walk base s ev v 6 ∧ Walk base t ev w 6 ∧
      Scan base d q 2 264 v ∧
      Scan base d q 2 264 w ∧
      (limbs v).value = d.e ∧ (limbs w).value = d.e := by
  obtain ⟨p,h₁,x₁⟩ := h.readE
  obtain ⟨l,g₁,x₂⟩ := g.readE
  have eq : (decodedEvents (loadInput .digest) s) = (decodedEvents (loadInput .digest) t) := by
    exact input_public .digest ⟨(h.pc.trans g.pc.symm),sp,by intro j hj;obtain rfl := List.mem_singleton.mp hj;exact (h.digest.trans g.digest.symm)⟩
      h.live g.live
      (by change Reads s.mem (s.readReg64 .x20);rw [h.digest];exact h.grants.hash)
      (by change Reads t.mem (t.readReg64 .x20);rw [g.digest];exact g.grants.hash)
  refine ⟨_,_,_,p,?_,h₁,g₁,x₁,x₂⟩
  rw [eq]
  exact l

theorem Scan.pair_reduceE (h : Scan base d q 2 264 s) (g : Scan base d q 2 264 t)
    (sp : s.sp = t.sp) (x₀ : (limbs s).value = d.e) (y₀ : (limbs t).value = d.e) :
    ∃ v w ev, Walk base s ev v 10 ∧ Walk base t ev w 10 ∧
      Scan base d q 2 304 v ∧
      Scan base d q 2 304 w ∧
      (limbs v).value = d.e % order ∧ (limbs w).value = d.e % order := by
  obtain ⟨p,h₁,x₁⟩ := h.reduceE x₀
  obtain ⟨l,g₁,x₂⟩ := g.reduceE y₀
  have eq : (decodedEvents reduction s) = (decodedEvents reduction t) := by
    exact reduction_public ⟨(h.pc.trans g.pc.symm),sp,by intro j hj;obtain rfl := List.mem_singleton.mp hj;exact (h.pool.trans g.pool.symm)⟩ h.ready g.ready
  refine ⟨_,_,_,p,?_,h₁,g₁,x₁,x₂⟩
  rw [eq]
  exact l

theorem Scan.pair_saveE (h : Scan base d q 2 304 s) (g : Scan base d q 2 304 t)
    (sp : s.sp = t.sp) (x₀ : (limbs s).value = d.e % order) (y₀ : (limbs t).value = d.e % order) :
    ∃ v w ev, Walk base s ev v 3 ∧ Walk base t ev w 3 ∧
      Scan base d q 3 316 v ∧
      Scan base d q 3 316 w := by
  obtain ⟨p,h₁⟩ := h.saveE x₀
  obtain ⟨l,g₁⟩ := g.saveE y₀
  have eq : (decodedEvents (storeWords 608) s) = (decodedEvents (storeWords 608) t) := by
    exact store_public 608 (h.pc.trans g.pc.symm) sp
      (h.context.write_slot 608 (by decide)) (g.context.write_slot 608 (by decide))
  refine ⟨_,_,_,p,?_,h₁,g₁⟩
  rw [eq]
  exact l

end Crypto.Secp256k1.Verify.ARM64
