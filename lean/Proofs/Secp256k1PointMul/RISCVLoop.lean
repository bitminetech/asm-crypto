import Proofs.Secp256k1PointMul.RISCVLoopResources

namespace Crypto.Secp256k1.PointMul.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.X25519.Invert.RISCV64 (observations)
open Crypto.BlsFp6Mul.RISCV64 (view)

set_option maxRecDepth 18000
set_option maxHeartbeats 6000000

def counterPC (base : Addr) (n : Nat) : Addr := base + if n = 0 then 242#64 else 156#64

structure LoopState (base : Addr) (s : CPU) (scalar : Nat) (point current : Point)
    (remaining : Nat) : Prop where
  work : Work base s
  scalarInput : WithScalar s
  scalarRead : scalarValue s = scalar
  pointRead : copiedBase s = residues point
  accumulatorRead : accumulator s = residues current
  index : s.reg 19#5 = BitVec.ofNat 64 remaining - 1#64
  pc : s.pc = counterPC base remaining

structure LoopFrame (s t : CPU) : Prop where
  regs : RegisterFrame s t
  outside : ∀ p, ¬(workspace s).Contains p → t.mem.cells p = s.mem.cells p

def LoopFrame.refl (s : CPU) : LoopFrame s s :=
  ⟨⟨rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩

theorem LoopFrame.trans {s t u : CPU} (a : LoopFrame s t) (b : LoopFrame t u) : LoopFrame s u := by
  have ws : workspace t = workspace s := by simp only [workspace, a.regs.stack]
  exact ⟨⟨b.regs.stack.trans a.regs.stack, b.regs.scalar.trans a.regs.scalar,
    b.regs.output.trans a.regs.output, b.regs.pool.trans a.regs.pool⟩,
    fun p h => (b.outside p (ws.symm ▸ h)).trans (a.outside p h)⟩

def Returned.loopFrame {base : Addr} {c : Child} {s t : CPU} (w : Work base s)
    (h : Returned base c s t) : LoopFrame s t :=
  ⟨⟨h.stack, h.scalar, h.output, h.pool⟩, h.outside_work w⟩

def RoundSelection.loopFrame {base : Addr} {i : Fin 256} {s t : CPU} (w : Work base s)
    (h : RoundSelection base s t i) : LoopFrame s t :=
  ⟨h.frame, h.outside_work w⟩

structure Geometry (base : Addr) : Prop where
  addExtent : ∀ r, (PointAdd.RISCV64.codeRegion (addBase base) r).Valid
  doubleExtent : ∀ r, (PointDouble.RISCV64.codeRegion (doubleBase base) r).Valid
  addLink : (base + 174#64) &&& ~~~(1#64) = base + 174#64
  doubleLink : (base + 164#64) &&& ~~~(1#64) = base + 164#64

structure CycleTranscript (base : Addr) (s t : CPU) (events : List (List Access)) (n : Nat) : Prop where
  work : Work base s
  scalar : WithScalar s
  bound : n < 256
  pc : s.pc = base + 156#64
  index : s.reg 19#5 = BitVec.ofNat 64 n
  parts : ∃ d a dLast aLast,
    let de := Child.double.entered s
    let ae := Child.add.entered d
    let dt := observations Child.double.prefix s ++ PointDouble.RISCV64.invocationTrace
      (view (PointDouble.RISCV64.borrowScope (doubleBase base) de) de) dLast
    let addedTrace := observations Child.add.prefix d ++ PointAdd.RISCV64.invocationTrace
      (view (PointAdd.RISCV64.borrowScope (addBase base) ae) ae) aLast
    Replay (imagesAt base) s dt d ∧ Replay (imagesAt base) d addedTrace a ∧
    Returned base .double s d ∧ Returned base .add d a ∧
    DoubleData base (view (PointDouble.RISCV64.borrowScope (doubleBase base) de) de) dLast ∧
    AddData base (view (PointAdd.RISCV64.borrowScope (addBase base) ae) ae) aLast ∧
    t = selectRound a ∧ events = (dt ++ addedTrace) ++ selectRoundEvents a

theorem LoopState.cycle {base : Addr} {s : CPU} {scalar : Nat} {point acc : Point} {n : Nat}
    (ready : LoopState base s scalar point acc (n + 1)) (bound : n < 256) (g : Geometry base) :
    ∃ t events, Replay (imagesAt base) s events t ∧ LoopState base t scalar point (round scalar point n acc) n ∧
      LoopFrame s t ∧ CycleTranscript base s t events n := by
  let bit : Fin 256 := ⟨n, bound⟩
  have pc : s.pc = base + 156#64 := by simpa [counterPC] using ready.pc
  have index : s.reg 19#5 = BitVec.ofNat 64 n := by
    rw [ready.index, BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _
  obtain ⟨d, dLast, dp, dr, dout, dData⟩ := ready.work.run_double acc pc ready.accumulatorRead g.doubleExtent g.doubleLink
  have dWork := ready.work.after_child dp dr
  have dFrame := dr.loopFrame ready.work
  obtain ⟨dScalar, dVal⟩ := ready.scalarInput.after_replay dp dr.stack dr.scalar dFrame.outside
  have dBase := (dr.keeps_base ready.work).trans ready.pointRead
  obtain ⟨a, aLast, ap, ar, aout, aData⟩ := dWork.run_add (double acc) point dr.pc dout dBase g.addExtent g.addLink
  have aWork := dWork.after_child ap ar
  have aFrame := ar.loopFrame dWork
  obtain ⟨aScalar, aVal⟩ := dScalar.after_replay ap ar.stack ar.scalar aFrame.outside
  have aIndex := ar.counter.trans (dr.counter.trans index)
  obtain ⟨sp, selected⟩ := select_round aWork aScalar bit ar.pc aIndex
  have sFrame := selected.loopFrame aWork
  obtain ⟨tScalar, tVal⟩ := aScalar.after_replay sp selected.frame.stack selected.frame.scalar sFrame.outside
  have work := aWork.after_replay sp selected.frame.stack
    (fun p tbl => sFrame.outside p (fun hit => aWork.apart p ⟨hit, tbl⟩))
  have prev : scalarValue a = scalar := aVal.trans (dVal.trans ready.scalarRead)
  have dKept : alternate a = alternate d := by
    unfold alternate
    rw [ar.stack]
    have addr : (pointSlot d 96).base = d.reg 2#5 + 96#64 := pointSlot_base d 96
    rw [← addr]
    apply point_stable (read_slot dWork 688 96 (by decide)).valid rfl
    intro p here
    have nested : (nestedArea d).Disjoint (pointSlot d 96) := by
      rw [nested_slot]
      exact Crypto.HMACSHA256.regionSlices_disjoint _ 0 592 688 96 dWork.readable.valid
        (by decide) (by change 784 ≤ 880; decide)
    have out : (pointSlot d 0).Disjoint (pointSlot d 96) :=
      Crypto.HMACSHA256.regionSlices_disjoint _ 592 96 688 96 dWork.readable.valid
        (by decide) (by change 784 ≤ 880; decide)
    exact ar.outside p (fun hit => nested p ⟨hit, here⟩) (fun hit => out p ⟨returned_slot d .add ▸ hit, here⟩)
  refine ⟨selectRound a, _, (dp.append ap).append sp, ⟨work, tScalar, tVal.trans prev,
    (selected.keeps_base aWork).trans ((ar.keeps_base dWork).trans dBase), ?_, ?_, ?_⟩,
    (dFrame.trans aFrame).trans sFrame, ⟨ready.work, ready.scalarInput, bound, pc, index, ?_⟩⟩
  · rw [selected.value, prev, aout, dKept, dout]
    cases b : scalar.testBit n <;> simp [round, b, bit]
  · exact selected.counter.trans (congrArg (· - 1#64) aIndex)
  · rw [selected.pc]
    change (if 0 < n then base + 156#64 else base + 242#64) = _
    by_cases zero : n = 0
    · simp [zero, counterPC]
    · simp [counterPC, zero, Nat.pos_of_ne_zero zero]
  · exact ⟨d, a, dLast, aLast, dp, ap, dr, ar, dData, aData, rfl, rfl⟩

inductive Rounds (base : Addr) : CPU → CPU → Nat → List (List Access) → Prop where
  | complete (s : CPU) : Rounds base s s 0 []
  | next {s mid t : CPU} {n : Nat} {this rest : List (List Access)}
      (round : CycleTranscript base s mid this n)
      (remaining : Rounds base mid t n rest) : Rounds base s t (n + 1) (this ++ rest)

theorem execute_rounds {base : Addr} (g : Geometry base) {s : CPU} {scalar : Nat} {point acc : Point} {n : Nat}
    (ready : LoopState base s scalar point acc n) (bound : n ≤ 256) :
    ∃ t events, Replay (imagesAt base) s events t ∧
      LoopState base t scalar point (run scalar point n acc) 0 ∧ LoopFrame s t ∧ Rounds base s t n events := by
  induction n generalizing s acc with
  | zero => exact ⟨s, [], .nil _, ready, .refl _, .complete _⟩
  | succ n ih =>
    obtain ⟨t, events, path, next, frame, trace⟩ := ready.cycle (by omega) g
    obtain ⟨out, later, replay, result, held, rest⟩ := ih next (by omega)
    exact ⟨out, events ++ later, path.append replay, result, frame.trans held, .next trace rest⟩

end Crypto.Secp256k1.PointMul.RISCV64
