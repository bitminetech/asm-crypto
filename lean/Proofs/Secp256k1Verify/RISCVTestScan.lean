import Proofs.Secp256k1Verify.RISCVScan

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

theorem Scan.test_zeroR (h : Scan base d q 0 382 s)
    (arg : (scalarWords s).value = d.r) :
    Walk base s (observations (zeroGate true) s) (runOps (zeroGate true) s) 4 ∧
    Scan base d q 0 (if d.r = 0 then 1806 else 398) (runOps (zeroGate true) s) ∧
    (scalarWords (runOps (zeroGate true) s)).value = d.r := by
  have eff := zero_effect true s
  have replay : Replay (program base) s (observations (zeroGate true) s) (runOps (zeroGate true) s) := by
    exact fragment_replay (zeroR_checked base) h.pc h.context.point.code h.context.point.exec
      (zero_grants true s)
  have step := h.advance eff.toSaved eff.memory (next := (if d.r = 0 then 1806 else 398)) (by
    rw [eff.pc,h.pc,arg]
    by_cases test : d.r = 0 <;> simp only [test,↓reduceIte,BitVec.add_assoc] <;> rfl) replay (by rw [PointMul.RISCV64.observations_length])
  exact ⟨step.1,step.2,by rw [eff.words,arg]⟩

theorem Scan.test_boundR (h : Scan base d q 0 398 s)
    (arg : (scalarWords s).value = d.r) :
    Walk base s (observations boundR s) (runOps boundR s) 18 ∧
    Scan base d q 0 (if d.r < order then 470 else 1806) (runOps boundR s) ∧
    (scalarWords (runOps boundR s)).value = d.r := by
  have eff := boundR_effect s h.context.order_words
  have replay : Replay (program base) s (observations boundR s) (runOps boundR s) := by
    exact fragment_replay (boundR_checked base) h.pc h.context.point.code h.context.point.exec
      (boundR_grants h.context.read_pool)
  have step := h.advance eff.toSaved eff.memory (next := (if d.r < order then 470 else 1806)) (by
    rw [eff.pc,h.pc,arg]
    by_cases test : d.r < order <;> simp only [test,↓reduceIte,BitVec.add_assoc] <;> rfl) replay (by rw [PointMul.RISCV64.observations_length])
  exact ⟨step.1,step.2,by rw [eff.words,arg]⟩

theorem Scan.test_zeroS (h : Scan base d q 1 782 s)
    (arg : (scalarWords s).value = d.z) :
    Walk base s (observations (zeroGate false) s) (runOps (zeroGate false) s) 4 ∧
    Scan base d q 1 (if d.z = 0 then 1806 else 798) (runOps (zeroGate false) s) ∧
    (scalarWords (runOps (zeroGate false) s)).value = d.z := by
  have eff := zero_effect false s
  have replay : Replay (program base) s (observations (zeroGate false) s) (runOps (zeroGate false) s) := by
    exact fragment_replay (zeroS_checked base) h.pc h.context.point.code h.context.point.exec
      (zero_grants false s)
  have step := h.advance eff.toSaved eff.memory (next := (if d.z = 0 then 1806 else 798)) (by
    rw [eff.pc,h.pc,arg]
    by_cases test : d.z = 0 <;> simp only [test,↓reduceIte,Bool.false_eq_true,BitVec.add_assoc] <;> rfl) replay (by rw [PointMul.RISCV64.observations_length])
  exact ⟨step.1,step.2,by rw [eff.words,arg]⟩

theorem Scan.test_boundS (h : Scan base d q 1 798 s)
    (arg : (scalarWords s).value = d.z) :
    Walk base s (observations boundS s) (runOps boundS s) 20 ∧
    Scan base d q 1 (if order / 2 < d.z then 1806 else 878) (runOps boundS s) ∧
    (scalarWords (runOps boundS s)).value = d.z := by
  have location : (s.pc + 5706#64) = base + 6072#64 + BitVec.ofNat 64 432 := by
    rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have rights : Readable s.mem (s.pc + 5706#64) := by
    rw [location]
    exact h.grants.table 432 (by decide) (by decide)
  have half : (wordsAt s (s.pc + 5706#64)).value = order / 2 := by
    rw [location]
    exact h.grants.data.half
  have eff := boundS_effect s half
  have replay : Replay (program base) s (observations boundS s) (runOps boundS s) := by
    exact fragment_replay (boundS_checked base) h.pc h.context.point.code h.context.point.exec
      (boundS_grants rights)
  have step := h.advance eff.toSaved eff.memory (next := (if order / 2 < d.z then 1806 else 878)) (by
    rw [eff.pc,h.pc,arg]
    by_cases test : order / 2 < d.z <;> simp only [test,↓reduceIte,BitVec.add_assoc] <;> rfl) replay (by rw [PointMul.RISCV64.observations_length])
  exact ⟨step.1,step.2,by rw [eff.words,arg]⟩

end Crypto.Secp256k1.Verify.RISCV64
