import Proofs.Secp256k1Verify.ARMPairScan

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

/-- All rejected scalars jump straight to the store of the zero flag. -/
def Routed (base : BitVec 64) (d : Request) (q : PointMul.Point) (s : State) :=
  if (0 < d.r ∧ d.r < order) ∧ 0 < d.z ∧ d.z ≤ order / 2 then
    Scan base d q 3 316 s
  else ∃ k, Scan base d q k 760 s

theorem Walk.bound {ev n m} (h : Walk base s ev t n) (le : n ≤ m) :
    Walk base s ev t m := {h with cost := h.cost.trans le}

theorem Scan.paired (h : Scan base d q 0 72 s) (g : Scan base d q 0 72 t)
    (sp : s.sp = t.sp) :
    ∃ u v ev, Walk base s ev u 400 ∧ Walk base t ev v 400 ∧
      Routed base d q u ∧ Routed base d q v := by
  obtain ⟨u1,v1,ev1,l1,r1,h1,g1,x1,y1⟩ :=
    h.pair_readR g sp
  obtain ⟨u2,v2,ev2,l2,r2,h2,g2,x2,y2⟩ :=
    h1.pair_zeroR g1 (l1.stack.trans (sp.trans r1.stack.symm)) x1 y1
  by_cases t2 : d.r = 0
  · rw [if_pos t2] at h2 g2
    have no : ¬ ((0 < d.r ∧ d.r < order) ∧ 0 < d.z ∧ d.z ≤ order / 2) := by omega
    exact ⟨_,_,_,((l1.join l2)).bound (by decide),((r1.join r2)).bound (by decide),
      by simp only [Routed,if_neg no];exact ⟨_,h2⟩,by simp only [Routed,if_neg no];exact ⟨_,g2⟩⟩
  rw [if_neg t2] at h2 g2
  obtain ⟨u3,v3,ev3,l3,r3,h3,g3,x3,y3⟩ :=
    h2.pair_boundR g2 (l2.stack.trans ((l1.stack.trans (sp.trans r1.stack.symm)).trans r2.stack.symm)) x2 y2
  by_cases t3 : d.r < order
  case neg =>
    rw [if_neg t3] at h3 g3
    have no : ¬ ((0 < d.r ∧ d.r < order) ∧ 0 < d.z ∧ d.z ≤ order / 2) := by omega
    exact ⟨_,_,_,(((l1.join l2).join l3)).bound (by decide),(((r1.join r2).join r3)).bound (by decide),
      by simp only [Routed,if_neg no];exact ⟨_,h3⟩,by simp only [Routed,if_neg no];exact ⟨_,g3⟩⟩
  rw [if_pos t3] at h3 g3
  obtain ⟨u4,v4,ev4,l4,r4,h4,g4⟩ :=
    h3.pair_saveR g3 (l3.stack.trans ((l2.stack.trans ((l1.stack.trans (sp.trans r1.stack.symm)).trans r2.stack.symm)).trans r3.stack.symm)) x3 y3
  obtain ⟨u5,v5,ev5,l5,r5,h5,g5,x5,y5⟩ :=
    h4.pair_advanceSig g4 (l4.stack.trans ((l3.stack.trans ((l2.stack.trans ((l1.stack.trans (sp.trans r1.stack.symm)).trans r2.stack.symm)).trans r3.stack.symm)).trans r4.stack.symm))
  obtain ⟨u6,v6,ev6,l6,r6,h6,g6,x6,y6⟩ :=
    h5.pair_readS g5 (l5.stack.trans ((l4.stack.trans ((l3.stack.trans ((l2.stack.trans ((l1.stack.trans (sp.trans r1.stack.symm)).trans r2.stack.symm)).trans r3.stack.symm)).trans r4.stack.symm)).trans r5.stack.symm)) x5 y5
  obtain ⟨u7,v7,ev7,l7,r7,h7,g7,x7,y7⟩ :=
    h6.pair_zeroS g6 (l6.stack.trans ((l5.stack.trans ((l4.stack.trans ((l3.stack.trans ((l2.stack.trans ((l1.stack.trans (sp.trans r1.stack.symm)).trans r2.stack.symm)).trans r3.stack.symm)).trans r4.stack.symm)).trans r5.stack.symm)).trans r6.stack.symm)) x6 y6
  by_cases t7 : d.z = 0
  · rw [if_pos t7] at h7 g7
    have no : ¬ ((0 < d.r ∧ d.r < order) ∧ 0 < d.z ∧ d.z ≤ order / 2) := by omega
    exact ⟨_,_,_,(((((((l1.join l2).join l3).join l4).join l5).join l6).join l7)).bound (by decide),(((((((r1.join r2).join r3).join r4).join r5).join r6).join r7)).bound (by decide),
      by simp only [Routed,if_neg no];exact ⟨_,h7⟩,by simp only [Routed,if_neg no];exact ⟨_,g7⟩⟩
  rw [if_neg t7] at h7 g7
  obtain ⟨u8,v8,ev8,l8,r8,h8,g8,x8,y8⟩ :=
    h7.pair_boundS g7 (l7.stack.trans ((l6.stack.trans ((l5.stack.trans ((l4.stack.trans ((l3.stack.trans ((l2.stack.trans ((l1.stack.trans (sp.trans r1.stack.symm)).trans r2.stack.symm)).trans r3.stack.symm)).trans r4.stack.symm)).trans r5.stack.symm)).trans r6.stack.symm)).trans r7.stack.symm)) x7 y7
  by_cases t8 : order / 2 < d.z
  · rw [if_pos t8] at h8 g8
    have no : ¬ ((0 < d.r ∧ d.r < order) ∧ 0 < d.z ∧ d.z ≤ order / 2) := by omega
    exact ⟨_,_,_,((((((((l1.join l2).join l3).join l4).join l5).join l6).join l7).join l8)).bound (by decide),((((((((r1.join r2).join r3).join r4).join r5).join r6).join r7).join r8)).bound (by decide),
      by simp only [Routed,if_neg no];exact ⟨_,h8⟩,by simp only [Routed,if_neg no];exact ⟨_,g8⟩⟩
  rw [if_neg t8] at h8 g8
  obtain ⟨u9,v9,ev9,l9,r9,h9,g9⟩ :=
    h8.pair_saveS g8 (l8.stack.trans ((l7.stack.trans ((l6.stack.trans ((l5.stack.trans ((l4.stack.trans ((l3.stack.trans ((l2.stack.trans ((l1.stack.trans (sp.trans r1.stack.symm)).trans r2.stack.symm)).trans r3.stack.symm)).trans r4.stack.symm)).trans r5.stack.symm)).trans r6.stack.symm)).trans r7.stack.symm)).trans r8.stack.symm)) x8 y8
  obtain ⟨u10,v10,ev10,l10,r10,h10,g10,x10,y10⟩ :=
    h9.pair_readE g9 (l9.stack.trans ((l8.stack.trans ((l7.stack.trans ((l6.stack.trans ((l5.stack.trans ((l4.stack.trans ((l3.stack.trans ((l2.stack.trans ((l1.stack.trans (sp.trans r1.stack.symm)).trans r2.stack.symm)).trans r3.stack.symm)).trans r4.stack.symm)).trans r5.stack.symm)).trans r6.stack.symm)).trans r7.stack.symm)).trans r8.stack.symm)).trans r9.stack.symm))
  obtain ⟨u11,v11,ev11,l11,r11,h11,g11,x11,y11⟩ :=
    h10.pair_reduceE g10 (l10.stack.trans ((l9.stack.trans ((l8.stack.trans ((l7.stack.trans ((l6.stack.trans ((l5.stack.trans ((l4.stack.trans ((l3.stack.trans ((l2.stack.trans ((l1.stack.trans (sp.trans r1.stack.symm)).trans r2.stack.symm)).trans r3.stack.symm)).trans r4.stack.symm)).trans r5.stack.symm)).trans r6.stack.symm)).trans r7.stack.symm)).trans r8.stack.symm)).trans r9.stack.symm)).trans r10.stack.symm)) x10 y10
  obtain ⟨u12,v12,ev12,l12,r12,h12,g12⟩ :=
    h11.pair_saveE g11 (l11.stack.trans ((l10.stack.trans ((l9.stack.trans ((l8.stack.trans ((l7.stack.trans ((l6.stack.trans ((l5.stack.trans ((l4.stack.trans ((l3.stack.trans ((l2.stack.trans ((l1.stack.trans (sp.trans r1.stack.symm)).trans r2.stack.symm)).trans r3.stack.symm)).trans r4.stack.symm)).trans r5.stack.symm)).trans r6.stack.symm)).trans r7.stack.symm)).trans r8.stack.symm)).trans r9.stack.symm)).trans r10.stack.symm)).trans r11.stack.symm)) x11 y11
  have yes : (0 < d.r ∧ d.r < order) ∧ 0 < d.z ∧ d.z ≤ order / 2 := by omega
  exact ⟨_,_,_,(((((((((((l1.join l2).join l3).join l4).join l5).join l6).join l7).join l8).join l9).join l10).join l11).join l12).bound (by decide),(((((((((((r1.join r2).join r3).join r4).join r5).join r6).join r7).join r8).join r9).join r10).join r11).join r12).bound (by decide),
    by rw [Routed,if_pos yes];exact h12,by rw [Routed,if_pos yes];exact g12⟩

end Crypto.Secp256k1.Verify.ARM64
