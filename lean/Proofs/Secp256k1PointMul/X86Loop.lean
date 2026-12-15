import Proofs.Secp256k1PointMul.X86SelectRound

namespace Crypto.Secp256k1.PointMul.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256 (regionSlice_inside regionSlices_disjoint)
open Crypto.P256.PointLoad (read_limbs_on)
open Crypto.P256.ModMul.X86_64 (readLimbs)

set_option maxRecDepth 17000
set_option maxHeartbeats 6500000

def counterPC (base : Val) (remaining : Nat) : Val := base + if remaining = 0 then 378#64 else 286#64

structure LoopState (base : Val) (a : Authority) (s : Cpu) (scalar : Nat) (point current : Point) (n : Nat) : Prop where
  work : Work base a s
  input : WithScalar a s
  value : scalarValue s = scalar
  copied : copiedBase s = residues point
  current : accumulator s = residues current
  counter : s.regs.get .r12 = BitVec.ofNat 64 n - 1#64
  pc : s.rip = counterPC base n

structure LoopFrame (s t : Cpu) : Prop where
  regs : RegisterFrame s t
  outside : ∀ p, ¬(workspace s).Contains p → t.mem.read p = s.mem.read p

def LoopFrame.refl (s : Cpu) : LoopFrame s s := ⟨⟨rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩

theorem LoopFrame.trans {s t u : Cpu} (a : LoopFrame s t) (b : LoopFrame t u) : LoopFrame s u := by
  have ws : workspace t = workspace s := by simp only [workspace, a.regs.stack]
  exact ⟨⟨b.regs.stack.trans a.regs.stack, b.regs.output.trans a.regs.output,
    b.regs.scalar.trans a.regs.scalar, b.regs.pool.trans a.regs.pool⟩,
    fun p h => (b.outside p (ws.symm ▸ h)).trans (a.outside p h)⟩

def Returned.loopFrame {base : Val} {a : Authority} {c : Child} {s t : Cpu}
    (w : Work base a s) (h : Returned base c s t) : LoopFrame s t :=
  ⟨⟨h.stack, h.output, h.scalar, h.pool⟩, h.outside_work w⟩

def RoundSelection.loopFrame {base : Val} {a : Authority} {s t : Cpu} {i : Fin 256}
    (w : Work base a s) (h : RoundSelection base s t i) : LoopFrame s t :=
  ⟨h.frame, fun p away => h.outside p (fun inside => away (regionSlice_inside _ 568 96 w.readable.valid
    (by change 664 ≤ 856; decide) p inside))⟩

theorem WithScalar.after_frame {a : Authority} {s t : Cpu} (scalar : WithScalar a s) (f : LoopFrame s t) :
    WithScalar a t ∧ scalarValue t = scalarValue s := by
  have shape : scalarRegion t = scalarRegion s := by simp only [scalarRegion, f.regs.scalar]
  have ws : workspace t = workspace s := by simp only [workspace, f.regs.stack]
  have stable p (h : (scalarRegion s).Contains p) :
      (byteView t.mem).cells p = (byteView s.mem).cells p := by
    have read := f.outside p (fun inside => scalar.apart p ⟨inside, h⟩)
    simp [byteView, Arm64.Memory.ofFn, read]
  refine ⟨⟨shape.symm ▸ scalar.readable, ?_⟩, ?_⟩
  · rw [shape, ws]
    exact scalar.apart
  · unfold scalarValue
    rw [shape]
    have raw := read_limbs_on scalar.readable.valid stable 0 (by change 32 ≤ 32; decide)
    simp only [BitVec.add_zero] at raw
    have agrees m p : readLimbs m p = Crypto.P256.ModAdd.ARM64.readLimbs (byteView m) p := by
      unfold readLimbs Crypto.P256.ModAdd.ARM64.readLimbs
      simp only [Crypto.X86_64.byteView_read64]
    rw [agrees, agrees, raw]

theorem RoundSelection.keeps_base {base : Val} {a : Authority} {s t : Cpu} {i : Fin 256}
    (w : Work base a s) (h : RoundSelection base s t i) : copiedBase t = copiedBase s := by
  have address : (secondSlot s).base = s.regs.get .rsp + 192#64 := by
    rw [secondSlot, slot]
    change s.regs.get .rsp - 568#64 + 760#64 = _
    bv_omega
  have sep : (firstSlot .double s).Disjoint (secondSlot s) :=
    regionSlices_disjoint _ 568 96 760 96 w.readable.valid (by decide) (by change 856 ≤ 856; decide)
  unfold copiedBase
  rw [h.frame.stack, ← address]
  exact point_stable (read_slot w 760 96 (by decide)).valid rfl
    (fun p hit => h.outside p (fun near => sep p ⟨near, hit⟩))

private theorem Returned.keeps_alternate {base : Val} {a : Authority} {s t : Cpu}
    (w : Work base a s) (h : Returned base .add s t) : alternate t = alternate s := by
  have address : (firstSlot .add s).base = s.regs.get .rsp + 96#64 := by
    rw [firstSlot, slot]
    change s.regs.get .rsp - 568#64 + 664#64 = _
    bv_omega
  unfold alternate
  rw [h.stack, ← address]
  apply point_stable (read_slot w 664 96 (by decide)).valid rfl
  intro p hit
  have f : (frameSlot .add s).Disjoint (firstSlot .add s) :=
    regionSlices_disjoint _ 0 568 664 96 w.readable.valid (by decide) (by change 760 ≤ 856; decide)
  have l : (linkSlot s).Disjoint (firstSlot .add s) :=
    regionSlices_disjoint _ 560 8 664 96 w.readable.valid (by decide) (by change 760 ≤ 856; decide)
  have o : (resultSlot .add s).Disjoint (firstSlot .add s) :=
    regionSlices_disjoint _ 568 96 664 96 w.readable.valid (by decide) (by change 760 ≤ 856; decide)
  exact h.outside p (fun x => f p ⟨x, hit⟩) (fun x => l p ⟨x, hit⟩) (fun x => o p ⟨x, hit⟩)

structure CycleTranscript (base : Val) (a : Authority) (s t : Cpu) (events : List Event) (n : Nat) : Prop where
  start : Work base a s
  scalar : WithScalar a s
  index : s.regs.get .r12 = BitVec.ofNat 64 n
  bound : n < 256
  pc : s.rip = base + 286#64
  body : ∃ d added dLast aLast,
    let dTrace := Child.double.callerTrace s ++ PointDouble.X86_64.invocationTrace (Child.double.entered s) dLast
    let aTrace := Child.add.callerTrace d ++ PointAdd.X86_64.invocationTrace (Child.add.entered d) aLast
    LinkedReplay (family base) a s dTrace d ∧ LinkedReplay (family base) a d aTrace added ∧
      Returned base .double s d ∧ Returned base .add d added ∧
      (∃ allowed, DoubleData base allowed (Child.double.entered s) dLast) ∧
      (∃ allowed, AddData base allowed (Child.add.entered d) aLast) ∧
      t = selectRound added ∧ events = (dTrace ++ aTrace) ++ selectRoundEvents added

theorem LoopState.cycle {base : Val} {a : Authority} {s : Cpu} {scalar : Nat} {point acc : Point} {n : Nat}
    (ready : LoopState base a s scalar point acc (n + 1)) (bound : n < 256) :
    ∃ t events, LinkedReplay (family base) a s events t ∧ LoopState base a t scalar point (round scalar point n acc) n ∧
      LoopFrame s t ∧ CycleTranscript base a s t events n := by
  let bit : Fin 256 := ⟨n, bound⟩
  have pc : s.rip = base + 286#64 := by simpa [counterPC] using ready.pc
  have index : s.regs.get .r12 = BitVec.ofNat 64 n := by rw [ready.counter, BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ _
  obtain ⟨d, dLast, dp, dr, dx, dData⟩ := ready.work.run_double acc pc ready.current
  have dWork := ready.work.after_replay dp dr.stack dr.live
  have dFrame := dr.loopFrame ready.work
  obtain ⟨dScalar, dVal⟩ := ready.input.after_frame dFrame
  have dBase := (dr.keeps_base ready.work).trans ready.copied
  obtain ⟨b, aLast, ap, ar, ax, aData⟩ := dWork.run_add (double acc) point dr.pc dx dBase
  have aWork := dWork.after_replay ap ar.stack ar.live
  have aFrame := ar.loopFrame dWork
  obtain ⟨aScalar, aVal⟩ := dScalar.after_frame aFrame
  have aIndex := ar.index.trans (dr.index.trans index)
  obtain ⟨sp, selected⟩ := select_round aWork aScalar bit ar.pc aIndex
  have sFrame := selected.loopFrame aWork
  obtain ⟨tScalar, tVal⟩ := aScalar.after_frame sFrame
  have work := aWork.after_replay sp selected.frame.stack selected.live
  have prev : scalarValue b = scalar := aVal.trans (dVal.trans ready.value)
  refine ⟨selectRound b, _, (dp.append ap).append sp, ⟨work, tScalar, tVal.trans prev,
    (selected.keeps_base aWork).trans ((ar.keeps_base dWork).trans dBase), ?_, ?_, ?_⟩,
    (dFrame.trans aFrame).trans sFrame, ⟨ready.work, ready.input, index, bound, pc, ?_⟩⟩
  · rw [selected.value, prev, ax, ar.keeps_alternate dWork, dx]
    cases b : scalar.testBit n <;> simp [round, b, bit]
  · exact selected.counter.trans (congrArg (· - 1#64) aIndex)
  · rw [selected.pc]
    change (if 0 < n then base + 286#64 else base + 378#64) = _
    by_cases zero : n = 0
    · simp [zero, counterPC]
    · simp [counterPC, zero, Nat.pos_of_ne_zero zero]
  · exact ⟨d, b, dLast, aLast, dp, ap, dr, ar, dData, aData, rfl, rfl⟩

inductive Rounds (base : Val) (a : Authority) : Cpu → Cpu → Nat → List Event → Prop where
  | complete (s : Cpu) : Rounds base a s s 0 []
  | next {s mid t : Cpu} {n : Nat} {this rest : List Event}
      (round : CycleTranscript base a s mid this n)
      (remaining : Rounds base a mid t n rest) : Rounds base a s t (n + 1) (this ++ rest)

theorem execute_rounds {base : Val} {a : Authority} {s : Cpu} {scalar : Nat} {point acc : Point} {n : Nat}
    (ready : LoopState base a s scalar point acc n) (bound : n ≤ 256) :
    ∃ t events, LinkedReplay (family base) a s events t ∧
      LoopState base a t scalar point (run scalar point n acc) 0 ∧ LoopFrame s t ∧ Rounds base a s t n events := by
  induction n generalizing s acc with
  | zero => exact ⟨s, [], .nil _, ready, .refl _, .complete _⟩
  | succ n ih =>
    obtain ⟨t, events, path, next, frame, trace⟩ := ready.cycle (by omega)
    obtain ⟨out, later, replay, result, held, rest⟩ := ih next (by omega)
    exact ⟨out, events ++ later, path.append replay, result, frame.trans held, .next trace rest⟩

end Crypto.Secp256k1.PointMul.X86_64
