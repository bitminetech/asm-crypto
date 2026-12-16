import Proofs.KzgEvaluate.Accumulator

set_option autoImplicit false
namespace Crypto.Kzg.Evaluate
open Crypto.Kzg.QuotientInDomain (domain domain_length Stream Holds Generated values)
open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside)
open Crypto.Kzg.BatchInverse (slot residue words)
open Crypto.Kzg.FrInverse (encodeValue)
open EthLib.Cryptography.Bls (Fr)

variable {r : Request} {z : Fr} {p : Address} {m n k : Arm64.Memory} {ws : List Fr}

theorem Request.Valid.rootPart (h : r.Valid) : ∀ p, r.roots.Contains p → r.scratch.Contains p :=
  regionSlice_inside _ _ _ h.work (by change 0+131072 ≤ 393216;decide)

theorem Request.Valid.factorPart (h : r.Valid) : ∀ p, r.factors.Contains p → r.scratch.Contains p :=
  regionSlice_inside _ _ _ h.work (by change 131072+131072 ≤ 393216;decide)

theorem Request.Valid.inversePart (h : r.Valid) : ∀ p, r.reciprocals.Contains p → r.scratch.Contains p :=
  regionSlice_inside _ _ _ h.work (by change 262144+131072 ≤ 393216;decide)

theorem batch_valid (h : r.Valid) (valid : (Region.mk p 8).Valid)
    (sep : (Region.mk p 8).Disjoint r.scratch) : (batchCall r p).Valid := by
  refine ⟨h.factors,valid,h.reciprocals,?_⟩
  intro q shared hit
  rcases shared with mem | mem
  · exact h.separate q ⟨mem,hit⟩
  · exact sep q ⟨mem,h.inversePart q hit⟩

theorem batch_aligned (h : r.Aligned) (aligned : p.toNat % 8 = 0) : (batchCall r p).Aligned := by
  refine ⟨?_,aligned,?_⟩
  all_goals
    have := h.2.2.1
    simp only [batchCall,Request.factors,Request.reciprocals,Request.scratch,regionSlice,
      BitVec.toNat_add,BitVec.toNat_ofNat]
    omega

theorem batch_read (r : Request) (count : m.read64 p = 4096#64) :
    BatchInverse.Request.read m (batchCall r p).args = batchCall r p := by
  simp only [batchCall,BatchInverse.Request.read,count]
  rfl

theorem Filled.public {m' n' : Arm64.Memory} (p : Address) (length : ws.length = 4096)
    (left : Filled r z m n 0 ws) (right : Filled r z m' n' 0 ws) :
    (batchCall r p).inputs n = (batchCall r p).inputs n' :=
  (left.inputs length p).trans (right.inputs length p).symm

theorem batch_result (original : r.Canonical m) (v : r.Valid)
    (f : Filled r (r.atZ m) n k 0 domain) {inverted cleared : Arm64.Memory}
    (output : (batchCall r p).outputs inverted =
      BatchInverse.reference ((batchCall r p).inputs k))
    (stable : Holds r.reciprocals inverted cleared)
    (generated : Generated r.roots cleared)
    (shared : ∀ q, r.shared q → cleared.cells q = m.cells q)
    (zero : residue cleared r.result = 0) :
    Accumulator r (r.atZ m) Fr.zero cleared 0 domain (r.polynomial m)
      (inverses (r.atZ m) domain) := by
  refine Accumulator.start original domain_length ?_ shared v ?_ zero
  · unfold QuotientInDomain.Stream
    rw [domain_length]
    exact values generated
  · refine (f.inverted domain_length p output).keep v.reciprocals ?_ stable
    rw [inverse_length,domain_length]
    exact le_rfl

#print axioms batch_result
end Crypto.Kzg.Evaluate
