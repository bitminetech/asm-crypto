import Proofs.Ed25519PointMul.RISCV64Public
import Proofs.Ed25519PointMul.RISCV64PairedAdd
import Proofs.Ed25519PointMul.RISCV64PairedDouble

namespace Crypto.Ed25519.PointMul.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.Ed25519.PointEncode (WellFormed fields)
open Crypto.Ed25519.PointAdd.RISCV64 (pointAt)
open Crypto.Ed25519.PublicKey.RISCV64 (observePolyCode observePolyCode_length)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
set_option maxRecDepth 16000
set_option maxHeartbeats 7500000

theorem doublePair {base : Addr} {c d : Call base} (same : SamePublic c d)
    {s t u v : CPU} {past : List (List Access)}
    (a : Dispatch c .double s u) (b : Dispatch d .double t v)
    (left : Trace base c.cpu c.start past u) (right : Trace base d.cpu d.start past v)
    (goodA : WellFormed (pointAt u (Child.input .double c.cpu).base))
    (goodB : WellFormed (pointAt v (Child.input .double d.cpu).base)) :
    ∃ x y events, Trace base c.cpu u events x ∧ Trace base d.cpu v events y ∧
      ChildResult c .double u x ∧ ChildResult d .double v y ∧ events.length ≤ 2332 := by
  let p := doubleCall c a left goodA
  let q := doubleCall d b right goodB
  have equal : PointDouble.RISCV64.SamePublic p q := by
    refine ⟨?_, ?_, ?_, a.link.trans b.link.symm⟩
    · change u.reg 2#5 = v.reg 2#5
      rw [a.stack, b.stack]
      unfold frameRegion
      rw [same.workspace]
    · change u.reg 10#5 = v.reg 10#5
      rw [a.left, b.left]
      unfold Child.input accumulatorRegion
      rw [same.workspace]
    · change u.reg 11#5 = v.reg 11#5
      rw [a.next, b.next]
      change (doubledRegion c.cpu).base = (doubledRegion d.cpu).base
      unfold doubledRegion
      rw [same.workspace]
  obtain ⟨g, h, events, runP, runQ, count, resultP, resultQ⟩ := PointDouble.RISCV64.pointMulPaired equal
  obtain ⟨x, traceP, provedP⟩ := transportDouble c a left goodA runP resultP
  obtain ⟨y, traceQ, provedQ⟩ := transportDouble d b right goodB runQ resultQ
  exact ⟨x, y, events, traceP, traceQ, provedP, provedQ, count⟩

theorem addPair {base : Addr} {c d : Call base} (same : SamePublic c d)
    {s t u v : CPU} {past : List (List Access)}
    (a : Dispatch c .add s u) (b : Dispatch d .add t v)
    (left : Trace base c.cpu c.start past u) (right : Trace base d.cpu d.start past v)
    (goodA : WellFormed (pointAt u (Child.input .add c.cpu).base))
    (goodB : WellFormed (pointAt v (Child.input .add d.cpu).base))
    (rightA : WellFormed (pointAt u (snapshotRegion c.cpu).base))
    (rightB : WellFormed (pointAt v (snapshotRegion d.cpu).base)) :
    ∃ x y events, Trace base c.cpu u events x ∧ Trace base d.cpu v events y ∧
      ChildResult c .add u x ∧ ChildResult d .add v y ∧ events.length ≤ 2798 := by
  let p := addCall c a left goodA rightA
  let q := addCall d b right goodB rightB
  have equal : PointAdd.RISCV64.SamePublic p q := by
    refine ⟨?_, ?_, ?_, ?_, a.link.trans b.link.symm⟩
    · change u.reg 2#5 = v.reg 2#5
      rw [a.stack, b.stack]
      unfold frameRegion
      rw [same.workspace]
    · change u.reg 10#5 = v.reg 10#5
      rw [a.left, b.left]
      unfold Child.input doubledRegion
      rw [same.workspace]
    · change u.reg 11#5 = v.reg 11#5
      rw [a.next, b.next]
      change (snapshotRegion c.cpu).base = (snapshotRegion d.cpu).base
      unfold snapshotRegion
      rw [same.workspace]
    · change u.reg 12#5 = v.reg 12#5
      rw [a.addOut (by decide), b.addOut (by decide)]
      unfold Child.output accumulatorRegion
      rw [same.workspace]
  obtain ⟨g, h, events, runP, runQ, count, resultP, resultQ⟩ := PointAdd.RISCV64.pointMulPaired equal
  obtain ⟨x, traceP, provedP⟩ := transportAdd c a left goodA rightA runP resultP
  obtain ⟨y, traceQ, provedQ⟩ := transportAdd d b right goodB rightB runQ resultQ
  exact ⟨x, y, events, traceP, traceQ, provedP, provedQ, count⟩

private theorem savedTwice {base : Addr} {c : Call base} {s u d v a : CPU}
    (setupD : Dispatch c .double s u) (resultD : ChildResult c .double u d)
    (setupA : Dispatch c .add d v) (resultA : ChildResult c .add v a)
    (i : Fin 13) (tracked : Tracked (frameSlot i.val).register) :
    a.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register :=
  (resultA.saved i).trans ((setupA.saved _ tracked).trans ((resultD.saved i).trans (setupD.saved _ tracked)))

def RoundValue {base : Addr} (c : Call base) (s t : CPU) (i : Fin 256) : Prop :=
  ∃ doubled added,
    (fields doubled).point = Crypto.Ed25519.PublicKey.double (fields (pointAt s (accumulatorRegion c.cpu).base)).point ∧
    (fields added).point = Crypto.Ed25519.PublicKey.add (fields doubled).point (fields (pointAt s (snapshotRegion c.cpu).base)).point ∧
    pointAt t (accumulatorRegion c.cpu).base =
      if ScalarBit (scalarAt s (scalarRegion c.cpu).base) i.val then added else doubled

theorem roundPair {base : Addr} {c f : Call base} (same : SamePublic c f)
    {s t : CPU} {past : List (List Access)} (left : Trace base c.cpu c.start past s)
    (right : Trace base f.cpu f.start past t) (i : Fin 256)
    (l : RoundInputs c s i) (r : RoundInputs f t i)
    (goodL : WellFormed (pointAt s (accumulatorRegion c.cpu).base))
    (goodR : WellFormed (pointAt t (accumulatorRegion f.cpu).base))
    (rightL : WellFormed (pointAt s (snapshotRegion c.cpu).base))
    (rightR : WellFormed (pointAt t (snapshotRegion f.cpu).base)) :
    ∃ x y events, Trace base c.cpu s events x ∧ Trace base f.cpu t events y ∧
      RoundResult c s x i ∧ RoundResult f t y i ∧
      WellFormed (pointAt x (accumulatorRegion c.cpu).base) ∧
      WellFormed (pointAt y (accumulatorRegion f.cpu).base) ∧
      events.length ≤ 5276 ∧ RoundValue c s x i ∧ RoundValue f t y i := by
  have commonSP : (frameRegion c.cpu).base = (frameRegion f.cpu).base := by
    unfold frameRegion
    rw [same.workspace]
  have ld := dispatch c .double left l.pc l.stack
  have rd := dispatch f .double right r.pc r.stack
  have dispatchD := dispatchPublic .double (l.pc.trans r.pc.symm) (l.stack.trans (commonSP.trans r.stack.symm))
  have lstart := left.append ld.path
  have rstart := right.append (dispatchD.symm ▸ rd.path)
  obtain ⟨age, bge, doubleEvents, dbL, dbR, resL, resR, doubleCount⟩ := doublePair same ld rd lstart rstart
    ((argumentBytes ld _).symm ▸ goodL) ((argumentBytes rd _).symm ▸ goodR)
  have la := dispatch c .add (lstart.append dbL) resL.pc resL.stack
  have ra := dispatch f .add (rstart.append dbR) resR.pc resR.stack
  have dispatchA := dispatchPublic .add (resL.pc.trans resR.pc.symm)
    (resL.stack.trans (commonSP.trans resR.stack.symm))
  have lnext := (lstart.append dbL).append la.path
  have rnext := (rstart.append dbR).append (dispatchA.symm ▸ ra.path)
  have snapL := (argumentBytes la (snapshotRegion c.cpu).base).trans
    ((doubleRight c resL).trans (argumentBytes ld (snapshotRegion c.cpu).base))
  have snapR := (argumentBytes ra (snapshotRegion f.cpu).base).trans
    ((doubleRight f resR).trans (argumentBytes rd (snapshotRegion f.cpu).base))
  obtain ⟨u, v, addEvents, addL, addR, sumL, sumR, addCount⟩ := addPair same la ra lnext rnext
    ((argumentBytes la _).symm ▸ resL.valid) ((argumentBytes ra _).symm ▸ resR.valid)
    (snapL.symm ▸ rightL) (snapR.symm ▸ rightR)
  obtain ⟨tailL, stepL, valueL⟩ := finishRound c i l ld resL la sumL lnext addL
  obtain ⟨tailR, stepR, valueR⟩ := finishRound f i r rd resR ra sumR rnext addR
  have idxL : u.reg 18#5 = BitVec.ofNat 64 i.val :=
    (savedTwice ld resL la sumL ⟨3, by decide⟩ (.inr (.inr (.inl rfl)))).trans l.idx
  have idxR : v.reg 18#5 = BitVec.ofNat 64 i.val :=
    (savedTwice rd resR ra sumR ⟨3, by decide⟩ (.inr (.inr (.inl rfl)))).trans r.idx
  have ptrL : u.reg 9#5 = (scalarRegion c.cpu).base :=
    (savedTwice ld resL la sumL ⟨2, by decide⟩ (.inr (.inl rfl))).trans l.scalar
  have ptrR : v.reg 9#5 = (scalarRegion f.cpu).base :=
    (savedTwice rd resR ra sumR ⟨2, by decide⟩ (.inr (.inl rfl))).trans r.scalar
  have ptr : u.reg 9#5 = v.reg 9#5 := by
    rw [ptrL, ptrR]
    exact same.scalar
  have suffixEq := suffixPublic same (sumL.pc.trans sumR.pc.symm) sumL.stack sumR.stack
    (idxL.trans idxR.symm) ptr
  refine ⟨_, _, _, ld.path.append (dbL.append (la.path.append (addL.append tailL))),
    (dispatchD.symm ▸ rd.path).append (dbR.append ((dispatchA.symm ▸ ra.path).append
      (addR.append (suffixEq.symm ▸ tailR)))), stepL, stepR, ?_, ?_, ?_, ?_, ?_⟩
  · rw [valueL]
    split
    · exact sumL.valid
    · exact resL.valid
  · rw [valueR]
    split
    · exact sumR.valid
    · exact resR.valid

  · simp only [List.length_append, observePolyCode_length, suffixEvents_length]
    change 3 + (doubleEvents.length + (4 + (addEvents.length + 139))) ≤ 5276
    omega
  · refine ⟨pointAt age (doubledRegion c.cpu).base, pointAt u (accumulatorRegion c.cpu).base,
      ?_, ?_, valueL⟩
    · have eq := resL.coordinates
      rwa [argumentBytes ld] at eq
    · have eq := sumL.coordinates
      rwa [argumentBytes la (Child.input .add c.cpu).base, snapL] at eq
  · refine ⟨pointAt bge (doubledRegion f.cpu).base, pointAt v (accumulatorRegion f.cpu).base,
      ?_, ?_, valueR⟩
    · have eq := resR.coordinates
      rwa [argumentBytes rd] at eq
    · have eq := sumR.coordinates
      rwa [argumentBytes ra (Child.input .add f.cpu).base, snapR] at eq

#print axioms roundPair

end Crypto.Ed25519.PointMul.RISCV64
