import Proofs.Secp256k1Sign.Copy
import Proofs.Secp256k1Sign.Stored
import Proofs.Secp256k1Sign.Exit

namespace Crypto.Secp256k1.Sign
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.ModAdd (Words)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Arm64 (Memory)
open EthLib.Cryptography.Secp256k1 (Fn)

set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
attribute [local irreducible] generatorX scalarCalls

structure SlotsAt (m : Memory) (sp : BitVec 64) (a : Slots) : Prop where
  bounded : a.Bounded
  x : (readLimbs m (sp + 128#64)).value = a.x.toNat
  s : (readLimbs m (sp + 160#64)).value = a.s.toNat

theorem SlotsAt.initial (m : Memory) (sp : BitVec 64) :
    SlotsAt m sp ⟨false,BitVec.ofNat 256 (readLimbs m (sp + 128#64)).value,
      BitVec.ofNat 256 (readLimbs m (sp + 160#64)).value⟩ := by
  refine ⟨by simp [Slots.Bounded],?_,?_⟩
  all_goals rw [BitVec.toNat_ofNat]
  all_goals exact (Nat.mod_eq_of_lt (Words.value_lt _)).symm

theorem same_limbs {m n : Memory} {p : BitVec 64}
    (h : ∀ i : Fin 32, n.cells (p + BitVec.ofNat 64 i.val) =
      m.cells (p + BitVec.ofNat 64 i.val)) : readLimbs n p = readLimbs m p := by
  have word (k : Nat) (hk : k ≤ 24) :
      n.read64 (p + BitVec.ofNat 64 k) = m.read64 (p + BitVec.ofNat 64 k) := by
    apply read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact h ⟨k+j.val,by omega⟩
  have l := word 0 (by decide)
  simp at l
  unfold readLimbs
  rw [l,word 8 (by decide),word 16 (by decide),word 24 (by decide)]

theorem SlotsAt.keep {m n sp a} (h : SlotsAt m sp a)
    (same : ∀ i : Fin 64, n.cells (sp + 128#64 + BitVec.ofNat 64 i.val) =
      m.cells (sp + 128#64 + BitVec.ofNat 64 i.val)) : SlotsAt n sp a := by
  refine ⟨h.bounded,?_,?_⟩
  · have eq : readLimbs n (sp + 128#64) = readLimbs m (sp + 128#64) :=
      same_limbs (fun j => same ⟨j.val,by omega⟩)
    rw [eq,h.x]
  · have eq : readLimbs n (sp + 160#64) = readLimbs m (sp + 160#64) := by
      apply same_limbs
      intro j
      have g := same ⟨32+j.val,by omega⟩
      rw [show sp + 160#64 = sp + 128#64 + 32#64 by bv_omega,BitVec.add_assoc (sp + 128#64)]
      simpa only [BitVec.ofNat_add] using g
    rw [eq,h.s]

theorem Copy.pair (m : Memory) (sp : BitVec 64) (take forward : Bool) :
    let t := written m sp take forward 8
    readLimbs t (sp + 128#64) = readLimbs m (sp + if take then 712#64 else 128#64) ∧
    readLimbs t (sp + 160#64) = readLimbs m (sp + if take then 744#64 else 160#64) := by
  have w0 := complete m sp take forward 0 (by decide)
  have w1 := complete m sp take forward 1 (by decide)
  have w2 := complete m sp take forward 2 (by decide)
  have w3 := complete m sp take forward 3 (by decide)
  have w4 := complete m sp take forward 4 (by decide)
  have w5 := complete m sp take forward 5 (by decide)
  have w6 := complete m sp take forward 6 (by decide)
  have w7 := complete m sp take forward 7 (by decide)
  cases take <;> simp [dest,source,offset,selectWord_eq,BitVec.add_assoc] at w0 w1 w2 w3 w4 w5 w6 w7
  all_goals simp [readLimbs,BitVec.add_assoc, *]

theorem merge_packed {m n sp a} (old : SlotsAt m sp a) (d e : Fn) (nonce : Nat)
    (x s : Words) (point : x.value = generatorX (operand nonce))
    (signature : s.value = scalarCalls (x.value % order) d.val e.val (operand nonce).val)
    (input : (readLimbs m (sp + 712#64)).value = x.value)
    (stored : Stored m n (sp + 744#64) s.value) (forward : Bool) :
    let take := eligible nonce x s && !a.full
    SlotsAt (Copy.written n sp take forward 8) sp (a.merge (draw d e nonce)) ∧
    (a.merge (draw d e nonce)).full = (a.full || take) := by
  have kept : SlotsAt n sp a := by
    apply old.keep
    intro i
    exact stored.outside _ (by have := i.isLt;bv_omega)
  have xeq : readLimbs n (sp + 712#64) = readLimbs m (sp + 712#64) := by
    apply same_limbs
    intro i
    exact stored.outside _ (by have := i.isLt;bv_omega)
  let take := eligible nonce x s && !a.full
  have both := Copy.pair n sp take forward
  refine ⟨⟨old.bounded.merge (draw_bounded d e nonce),?_,?_⟩,?_⟩
  · rw [both.1,pick_draw a d e nonce x s point signature]
    change (readLimbs n (sp + if take then 712#64 else 128#64)).value =
      (if take then BitVec.ofNat 256 x.value else a.x).toNat
    cases take <;> simp [xeq,input,kept.x]
    exact (Nat.mod_eq_of_lt x.value_lt).symm
  · rw [both.2,pick_draw a d e nonce x s point signature]
    change (readLimbs n (sp + if take then 744#64 else 160#64)).value =
      (if take then BitVec.ofNat 256 s.value else a.s).toNat
    cases take <;> simp [stored.value,kept.s]
    exact (Nat.mod_eq_of_lt s.value_lt).symm
  · rw [pick_draw a d e nonce x s point signature]

end Crypto.Secp256k1.Sign
