import Proofs.KzgFrInverse.RISCVLoop
import Proofs.KzgFrInverse.RISCVPublicProduct
import Proofs.KzgFrInverse.RISCVPublicControl

namespace Crypto.Kzg.FrInverse.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.X25519.Invert.RISCV64 (observations)
open EthLib.Cryptography.Bls (Fr)

structure RoundPublic (s t : CPU) : Prop where
  stack : s.reg 2#5 = t.reg 2#5
  destination : s.reg 9#5 = t.reg 9#5
  exponent : s.reg 18#5 = t.reg 18#5

private theorem square_run {base : Addr} {s : CPU} (r : RoundResources base s)
    (pc : s.pc = powerBase base + 0x80#64) (a : Fr)
    (value : (readLimbs s.mem (accumulator s)).value = encodeValue a) :
    RoundProductResult .square base s (squared s) a a := by
  apply (r.product .square pc).retire a a value
  change (readLimbs s.mem (s.reg 2#5 + 0#64)).value = _
  rw [BitVec.add_zero]
  exact value

private theorem join_round_events (bit : Bool)
    (squareS squareT testS testT mulS mulT latchS latchT : List (List Access))
    (square : squareS = squareT) (test : testS = testT)
    (mul : bit = true → mulS = mulT) (latch : latchS = latchT) :
    ((squareS ++ testS) ++ (if bit then mulS else [])) ++ latchS =
      ((squareT ++ testT) ++ (if bit then mulT else [])) ++ latchT := by
  rw [square, test, latch]
  cases bit
  · rfl
  · rw [mul rfl]

attribute [local irreducible] inverseExponent inspected squared selected afterRound

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem round_events_public {base : Addr} {s t : CPU} (i : Fin 256) {a b c d : Fr}
    (resS : RoundResources base s) (resT : RoundResources base t)
    (pcS : s.pc = powerBase base + 0x80#64) (pcT : t.pc = powerBase base + 0x80#64)
    (constantTime : RoundPublic s t)
    (countS : s.reg 19#5 = BitVec.ofNat 64 i.val) (countT : t.reg 19#5 = BitVec.ofNat 64 i.val)
    (valueS : (readLimbs s.mem (accumulator s)).value = encodeValue c)
    (valueT : (readLimbs t.mem (accumulator t)).value = encodeValue d)
    (left : RoundState base s (afterRound s (inverseExponent.testBit i.val)) i a c)
    (right : RoundState base t (afterRound t (inverseExponent.testBit i.val)) i b d) :
    roundEvents s (inverseExponent.testBit i.val) = roundEvents t (inverseExponent.testBit i.val) := by
  have sqS := square_run resS pcS c valueS
  have sqT := square_run resT pcT d valueT
  have pubSquare := ProductSite.square.events_public pcS pcT constantTime.stack
  have enterS := sqS.registers.pc
  have enterT := sqT.registers.pc
  have spS := sqS.registers.stack
  have spT := sqT.registers.stack
  have expS := sqS.registers.exponent
  have expT := sqT.registers.exponent
  have idxS := sqS.registers.counter.trans countS
  have idxT := sqT.registers.counter.trans countT
  have obs := TestSite.round.observations_public (enterS.trans enterT.symm)
    (expS.trans (constantTime.exponent.trans expT.symm)) i idxS idxT
  have conditions (u : CPU) (loaded : ExponentLoaded (squared u))
      (pc : (squared u).pc = powerBase base + 0x8a#64) (idx : (squared u).reg 19#5 = BitVec.ofNat 64 i.val)
      (set : inverseExponent.testBit i.val = true) :
      (inspected u).pc = powerBase base + BitVec.ofNat 64 ProductSite.multiply.prepareOffset := by
    have done : (inspected u).pc = TestSite.round.next ((squared u).pc + 12#64) (inverseExponent.testBit i.val) :=
      by unfold inspected; exact (read_exponent_effect .round (squared u) i idx loaded).1
    rw [done, set, pc]
    simp only [TestSite.next, if_true, BitVec.add_assoc]
    rfl
  have regs (u : CPU) : (inspected u).reg 2#5 = (squared u).reg 2#5 :=
    by unfold inspected; exact TestSite.round.control_keeps _ _ (by decide)
  have latch : (selected s (inverseExponent.testBit i.val)).pc = (selected t (inverseExponent.testBit i.val)).pc :=
    left.atLatch.trans right.atLatch.symm
  have mul (set : inverseExponent.testBit i.val = true) :
      ProductSite.multiply.events (inspected s) = ProductSite.multiply.events (inspected t) := by
    have y := resS.after_product sqS pcS
    have z := resT.after_product sqT pcT
    have same : (inspected s).reg 2#5 = (inspected t).reg 2#5 :=
      (regs s).trans (spS.trans (constantTime.stack.trans (spT.symm.trans (regs t).symm)))
    exact ProductSite.multiply.events_public
      (conditions s y.exponent enterS idxS set) (conditions t z.exponent enterT idxT set) same
  have final : observations TestSite.round.latch (selected s (inverseExponent.testBit i.val)) =
      observations TestSite.round.latch (selected t (inverseExponent.testBit i.val)) := by
    rw [TestSite.latch_observations, TestSite.latch_observations, latch]
  exact join_round_events _ _ _ _ _ _ _ _ _ pubSquare obs mul final

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem loop_events_public {base : Addr} {s t : CPU} (n : Nat) (fits : n < 255)
    (resS : RoundResources base s) (resT : RoundResources base t)
    (pcS : s.pc = powerBase base + 0x80#64) (pcT : t.pc = powerBase base + 0x80#64)
    (shared : RoundPublic s t)
    (countS : s.reg 19#5 = BitVec.ofNat 64 n) (countT : t.reg 19#5 = BitVec.ofNat 64 n)
    (a b : Fr) (consumed : Nat)
    (inputS : (readLimbs s.mem (copyAddress s)).value = encodeValue a)
    (inputT : (readLimbs t.mem (copyAddress t)).value = encodeValue b)
    (valueS : (readLimbs s.mem (accumulator s)).value = encodeValue (Fr.powNat a consumed))
    (valueT : (readLimbs t.mem (accumulator t)).value = encodeValue (Fr.powNat b consumed)) :
    loopEvents (n + 1) s = loopEvents (n + 1) t := by
  induction n generalizing s t consumed with
  | zero =>
    have left := resS.step pcS ⟨0, by decide⟩ a (Fr.powNat a consumed) countS inputS valueS
    have right := resT.step pcT ⟨0, by decide⟩ b (Fr.powNat b consumed) countT inputT valueT
    simpa only [loopEvents, List.append_nil] using round_events_public ⟨0, by decide⟩ resS resT
      pcS pcT shared countS countT valueS valueT left right
  | succ n ih =>
    let ix : Fin 256 := ⟨n + 1, by omega⟩
    have left := resS.step pcS ix a (Fr.powNat a consumed) countS inputS valueS
    have right := resT.step pcT ix b (Fr.powNat b consumed) countT inputT valueT
    have now := round_events_public ix resS resT pcS pcT shared countS countT valueS valueT left right
    have advance (u : CPU) (baseState : Fr)
        (r : RoundState base u (afterRound u (inverseExponent.testBit (n + 1))) ix baseState (Fr.powNat baseState consumed)) :
        let out := afterRound u (inverseExponent.testBit (n + 1))
        out.pc = powerBase base + 0x80#64 ∧ out.reg 19#5 = BitVec.ofNat 64 n ∧
          (readLimbs out.mem (accumulator out)).value =
            encodeValue (Fr.powNat baseState (appendBit consumed (inverseExponent.testBit (n + 1)))) := by
      have chosen : (readLimbs (afterRound u (inverseExponent.testBit (n + 1))).mem
          (accumulator (afterRound u (inverseExponent.testBit (n + 1))))).value =
          encodeValue (if inverseExponent.testBit (n + 1) then (Fr.powNat baseState consumed * Fr.powNat baseState consumed) * baseState
            else Fr.powNat baseState consumed * Fr.powNat baseState consumed) := r.value
      have numeric := round_value baseState consumed (inverseExponent.testBit (n + 1))
      refine ⟨?_, ?_, chosen.trans numeric⟩
      · have whereAt : (afterRound u (inverseExponent.testBit (n + 1))).pc =
            powerBase base + (if n + 1 = 0 then 0xb2#64 else 0x80#64) := r.pc
        simpa using whereAt
      · have idx : (afterRound u (inverseExponent.testBit (n + 1))).reg 19#5 =
            BitVec.ofNat 64 (n + 1) - 1#64 := r.count
        rw [idx, BitVec.ofNat_add, BitVec.add_sub_cancel]
    obtain ⟨posS, nextS, newS⟩ := advance s a left
    obtain ⟨posT, nextT, newT⟩ := advance t b right
    have preserved : RoundPublic (afterRound s (inverseExponent.testBit (n + 1))) (afterRound t (inverseExponent.testBit (n + 1))) :=
      ⟨left.stack.trans (shared.stack.trans right.stack.symm),
        left.destination.trans (shared.destination.trans right.destination.symm),
        left.exponentPtr.trans (shared.exponent.trans right.exponentPtr.symm)⟩
    have later := ih (by omega) left.resources right.resources posS posT preserved nextS nextT _ left.input right.input newS newT
    exact congrArg₂ List.append now later

end Crypto.Kzg.FrInverse.RISCV64
