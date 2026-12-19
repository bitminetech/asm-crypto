import Proofs.Secp256k1Verify.X86Scan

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

theorem Scan.test_zeroR (h : Scan base a d q 0 86 s)
    (arg : (limbs s).value = d.r) :
    Walk base a s (parentTrace (zeroGate true) s) (runOps (zeroGate true) s) 5 ∧
    Scan base a d q 0 (if d.r = 0 then 1107 else 104) (runOps (zeroGate true) s) ∧
    (limbs (runOps (zeroGate true) s)).value = d.r := by
  have eff := zero_effect true s h.live (by rw [h.pc,BitVec.add_assoc];exact h.grants.target)
  have replay : LinkedReplay (family base) a s (parentTrace (zeroGate true) s) (runOps (zeroGate true) s) := by
    exact fragment_replay zeroR_checked h.pc h.context.point.code.loaded h.context.point.code.rights
      (zero_grants true a s) eff.live
  have step := h.advance eff.toSaved eff.memory (next := (if d.r = 0 then 1107 else 104)) (by
    rw [eff.pc,h.pc,arg]
    by_cases test : d.r = 0 <;> simp only [test,↓reduceIte,BitVec.add_assoc] <;> rfl) replay (by rw [ECDH.X86_64.parent_trace_length])
  exact ⟨step.1,step.2,by rw [eff.words,arg]⟩

theorem Scan.test_boundR (h : Scan base a d q 0 104 s)
    (arg : (limbs s).value = d.r) :
    Walk base a s (parentTrace boundR s) (runOps boundR s) 9 ∧
    Scan base a d q 0 (if d.r < order then 137 else 1107) (runOps boundR s) ∧
    (limbs (runOps boundR s)).value = d.r := by
  have eff := boundR_effect s h.live h.context.order_words (by rw [h.pc,BitVec.add_assoc];exact h.grants.target)
  have replay : LinkedReplay (family base) a s (parentTrace boundR s) (runOps boundR s) := by
    exact fragment_replay boundR_checked h.pc h.context.point.code.loaded h.context.point.code.rights
      (boundR_grants h.live h.context.read_pool) eff.live
  have step := h.advance eff.toSaved eff.memory (next := (if d.r < order then 137 else 1107)) (by
    rw [eff.pc,h.pc,arg]
    by_cases test : d.r < order <;> simp only [test,↓reduceIte,BitVec.add_assoc] <;> rfl) replay (by rw [ECDH.X86_64.parent_trace_length])
  exact ⟨step.1,step.2,by rw [eff.words,arg]⟩

theorem Scan.test_zeroS (h : Scan base a d q 1 197 s)
    (arg : (limbs s).value = d.z) :
    Walk base a s (parentTrace (zeroGate false) s) (runOps (zeroGate false) s) 5 ∧
    Scan base a d q 1 (if d.z = 0 then 1107 else 215) (runOps (zeroGate false) s) ∧
    (limbs (runOps (zeroGate false) s)).value = d.z := by
  have eff := zero_effect false s h.live (by rw [h.pc,BitVec.add_assoc];exact h.grants.target)
  have replay : LinkedReplay (family base) a s (parentTrace (zeroGate false) s) (runOps (zeroGate false) s) := by
    exact fragment_replay zeroS_checked h.pc h.context.point.code.loaded h.context.point.code.rights
      (zero_grants false a s) eff.live
  have step := h.advance eff.toSaved eff.memory (next := (if d.z = 0 then 1107 else 215)) (by
    rw [eff.pc,h.pc,arg]
    by_cases test : d.z = 0 <;> simp only [test,↓reduceIte,Bool.false_eq_true,BitVec.add_assoc] <;> rfl) replay (by rw [ECDH.X86_64.parent_trace_length])
  exact ⟨step.1,step.2,by rw [eff.words,arg]⟩

theorem Scan.test_boundS (h : Scan base a d q 1 215 s)
    (arg : (limbs s).value = d.z) :
    Walk base a s (parentTrace boundS s) (runOps boundS s) 10 ∧
    Scan base a d q 1 (if order / 2 < d.z then 1107 else 255) (runOps boundS s) ∧
    (limbs (runOps boundS s)).value = d.z := by
  have location : (s.rip + 6305#64) = base + 6088#64 + BitVec.ofNat 64 432 := by
    rw [h.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have rights : Allowed a false (s.rip + 6305#64) := by
    rw [location]
    exact h.grants.table 432 (by decide) (by decide)
  have half : (readLimbs (byteView s.mem) (s.rip + 6305#64)).value = order / 2 := by
    rw [location]
    exact h.grants.data.half
  have eff := boundS_effect s h.live (by rw [h.pc,BitVec.add_assoc];exact h.grants.target) half
  have replay : LinkedReplay (family base) a s (parentTrace boundS s) (runOps boundS s) := by
    exact fragment_replay boundS_checked h.pc h.context.point.code.loaded h.context.point.code.rights
      (boundS_grants h.live rights) eff.live
  have step := h.advance eff.toSaved eff.memory (next := (if order / 2 < d.z then 1107 else 255)) (by
    rw [eff.pc,h.pc,arg]
    by_cases test : order / 2 < d.z <;> simp only [test,↓reduceIte,BitVec.add_assoc] <;> rfl) replay (by rw [ECDH.X86_64.parent_trace_length])
  exact ⟨step.1,step.2,by rw [eff.words,arg]⟩

end Crypto.Secp256k1.Verify.X86_64
