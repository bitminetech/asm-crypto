import Proofs.KzgFrPow.RISCVRounds
import Proofs.KzgFrPow.RISCVPublicProduct
import Proofs.KzgFrPow.RISCVPublicPrefix
import Proofs.KzgFrPow.RISCVPublicControl

namespace Crypto.Kzg.FrPow.RISCV64

open Crypto.Kzg.FrInverse (encodeValue appendBit)
open Crypto.Kzg.FrInverse.RISCV64 (copy_iterations_reach)
open Crypto.X25519.Invert.RISCV64 (Op)

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.X25519.Invert.RISCV64 (observations)
open EthLib.Cryptography.Bls (Fr)

structure RoundPublic (s t : CPU) : Prop where
  stack : s.reg 2#5 = t.reg 2#5
  destination : s.reg 9#5 = t.reg 9#5
  exponent : s.reg 18#5 = t.reg 18#5

private theorem copy_square_public {s t : CPU} (pc : s.pc = t.pc)
    (sp : s.reg 2#5 = t.reg 2#5) : squareSelectionEvents s = squareSelectionEvents t := by
  have setupTrace (u : CPU) : observations squareCursors u = positionEvents u.pc [4, 2, 2] := by
    apply place_only select_checked.1
    intro op hit w
    simp only [squareCursors, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl | rfl <;> rfl
  obtain ⟨a,b,c,d,_⟩ := square_cursors s
  obtain ⟨e,f,g,h,_⟩ := square_cursors t
  have same : PublicCopy (squareReady s) (squareReady t) :=
    ⟨a.trans ((congrArg (· + 8#64) pc).trans e.symm),
      b.trans ((congrArg (· + 64#64) sp).trans f.symm), c.trans (sp.trans g.symm), d.trans h.symm⟩
  unfold squareSelectionEvents
  rw [setupTrace, setupTrace, pc, copy_events_public 4 same]

attribute [local irreducible] ProductSite.result inspected roundResult

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem round_events_public {e : ExponentWords} {base : Addr} {s t : CPU} (i : Fin 256) {a b c d : Fr}
    (pcS : s.pc = base + 0x80#64) (pcT : t.pc = base + 0x80#64)
    (constantTime : RoundPublic s t)
    (left : RoundResult base e s (roundResult s (e.value.testBit i.val)) i a c)
    (right : RoundResult base e t (roundResult t (e.value.testBit i.val)) i b d) :
    roundEvents s (e.value.testBit i.val) = roundEvents t (e.value.testBit i.val) := by
  have pubSquare := ProductSite.square.events_public pcS pcT constantTime.stack
  obtain ⟨squarePCs, squarePtrs, squareCountS⟩ := left.squarePublic
  obtain ⟨squarePCt, squarePtrt, squareCountT⟩ := right.squarePublic
  have obs := TestSite.round.observations_public (squarePCs.trans squarePCt.symm)
    (squarePtrs.trans (constantTime.exponent.trans squarePtrt.symm)) i squareCountS squareCountT
  have sameSP := left.inspectStack.trans (constantTime.stack.trans right.inspectStack.symm)
  have choiceTrace : selectedEvents (inspected s) (e.value.testBit i.val) =
      selectedEvents (inspected t) (e.value.testBit i.val) := by
    cases h : e.value.testBit i.val
    · exact copy_square_public (left.inspectPublic.trans right.inspectPublic.symm) sameSP
    · have mulS : (inspected s).pc = base + 0xa2#64 := by simpa only [h, if_true] using left.inspectPublic
      have mulT : (inspected t).pc = base + 0xa2#64 := by simpa only [h, if_true] using right.inspectPublic
      have call := ProductSite.multiply.events_public mulS mulT sameSP
      have returned (u : CPU) (p : (selected u true).pc = base + 0xc8#64) :
          (ProductSite.multiply.result (inspected u)).pc = base + 0xac#64 := by
        unfold selected at p
        change (ProductSite.multiply.result (inspected u)).pc + 28#64 = _ at p
        bv_omega
      have jump : observations [skipSquare] (ProductSite.multiply.result (inspected s)) =
          observations [skipSquare] (ProductSite.multiply.result (inspected t)) := by
        change [[Access.fetch (ProductSite.multiply.result (inspected s)).pc 2]] =
          [[Access.fetch (ProductSite.multiply.result (inspected t)).pc 2]]
        rw [returned s (by simpa only [h] using left.beforeLatch), returned t (by simpa only [h] using right.beforeLatch)]
      exact congrArg₂ List.append call jump
  have final : observations TestSite.round.latch (selected s (e.value.testBit i.val)) =
      observations TestSite.round.latch (selected t (e.value.testBit i.val)) := by
    rw [TestSite.latch_observations, TestSite.latch_observations, left.beforeLatch, right.beforeLatch]
  exact congrArg₂ List.append (congrArg₂ List.append (congrArg₂ List.append pubSquare obs) choiceTrace) final

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem loop_events_public {e : ExponentWords} {base : Addr} {s t : CPU} (n : Nat) (fits : n < 256)
    (resS : RoundResources base s e) (resT : RoundResources base t e)
    (pcS : s.pc = base + 0x80#64) (pcT : t.pc = base + 0x80#64)
    (shared : RoundPublic s t)
    (countS : s.reg 19#5 = BitVec.ofNat 64 n) (countT : t.reg 19#5 = BitVec.ofNat 64 n)
    (a b : Fr) (consumed : Nat)
    (inputS : (readLimbs s.mem (copyAddress s)).value = encodeValue a)
    (inputT : (readLimbs t.mem (copyAddress t)).value = encodeValue b)
    (valueS : (readLimbs s.mem (accumulator s)).value = encodeValue (Fr.powNat a consumed))
    (valueT : (readLimbs t.mem (accumulator t)).value = encodeValue (Fr.powNat b consumed)) :
    loopEventsFor e (n + 1) s = loopEventsFor e (n + 1) t := by
  induction n generalizing s t consumed with
  | zero =>
    have left := resS.step pcS ⟨0, by decide⟩ a (Fr.powNat a consumed) countS inputS valueS
    have right := resT.step pcT ⟨0, by decide⟩ b (Fr.powNat b consumed) countT inputT valueT
    simpa only [loopEventsFor, List.append_nil] using round_events_public ⟨0, by decide⟩ pcS pcT shared left right
  | succ n ih =>
    let ix : Fin 256 := ⟨n + 1, by omega⟩
    have left := resS.step pcS ix a (Fr.powNat a consumed) countS inputS valueS
    have right := resT.step pcT ix b (Fr.powNat b consumed) countT inputT valueT
    have now := round_events_public ix pcS pcT shared left right
    have advance (u : CPU) (baseState : Fr)
        (r : RoundResult base e u (roundResult u (e.value.testBit (n + 1))) ix baseState (Fr.powNat baseState consumed)) :
        let out := roundResult u (e.value.testBit (n + 1))
        out.pc = base + 0x80#64 ∧ out.reg 19#5 = BitVec.ofNat 64 n ∧
          (readLimbs out.mem (accumulator out)).value =
            encodeValue (Fr.powNat baseState (appendBit consumed (e.value.testBit (n + 1)))) := by
      have chosen : (readLimbs (roundResult u (e.value.testBit (n + 1))).mem
          (accumulator (roundResult u (e.value.testBit (n + 1))))).value =
          encodeValue (if e.value.testBit (n + 1) then (Fr.powNat baseState consumed * Fr.powNat baseState consumed) * baseState
            else Fr.powNat baseState consumed * Fr.powNat baseState consumed) := r.result
      have numeric := round_value baseState consumed (e.value.testBit (n + 1))
      refine ⟨?_, ?_, chosen.trans numeric⟩
      · have whereAt : (roundResult u (e.value.testBit (n + 1))).pc =
            base + (if n + 1 = 0 then 0xce#64 else 0x80#64) := r.pc
        simpa using whereAt
      · have idx : (roundResult u (e.value.testBit (n + 1))).reg 19#5 =
            BitVec.ofNat 64 (n + 1) - 1#64 := r.counter
        rw [idx, BitVec.ofNat_add, BitVec.add_sub_cancel]
    obtain ⟨posS, nextS, newS⟩ := advance s a left
    obtain ⟨posT, nextT, newT⟩ := advance t b right
    have preserved : RoundPublic (roundResult s (e.value.testBit (n + 1))) (roundResult t (e.value.testBit (n + 1))) :=
      ⟨left.stack.trans (shared.stack.trans right.stack.symm),
        left.destination.trans (shared.destination.trans right.destination.symm),
        left.expPtr.trans (shared.exponent.trans right.expPtr.symm)⟩
    have later := ih (by omega) left.resources right.resources posS posT preserved nextS nextT _ left.source right.source newS newT
    exact congrArg₂ List.append now later

end Crypto.Kzg.FrPow.RISCV64
