import Proofs.Secp256k1PointMul.ARMWork

namespace Crypto.Secp256k1.PointMul.ARM64

open Arm64 (State)
open Crypto.Baseline (Region)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ARM64.Imported (InstructionObservation runDecoded caller_outside_delta caller_region_read
  caller_region_write)
open Crypto.HMACSHA256 (regionSlice_inside regionSlice_valid disjoint_subsets)
open Crypto.HMACSHA256.ARM64 (decodedEvents writeWords_outside)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PointLoad (read_limbs_on)

set_option maxRecDepth 19000
set_option maxHeartbeats 11000000

def scalarRegion (s : State) : Region := ⟨s.readReg64 .x20, 32⟩

def scalarValue (s : State) : Nat := (readLimbs s.mem (scalarRegion s).base).value

structure WithScalar (s : State) : Prop where
  readable : Crypto.P256.PointLoad.ARM64.Readable s.mem (scalarRegion s)
  independent : (traceWorkspace s).Disjoint (scalarRegion s)

theorem WithScalar.kept {base : BitVec 64} {s t : State} {events}
    (wh : WithScalar s) (path : LinkedExecution (imageAt base) s events t) (frame : RoundRegisters s t)
    (outside : ∀ p, ¬(traceWorkspace s).Contains p → t.mem.cells p = s.mem.cells p) :
    WithScalar t ∧ scalarValue t = scalarValue s := by
  have same : scalarRegion t = scalarRegion s := by simp [scalarRegion, frame.scalar]
  have work : traceWorkspace t = traceWorkspace s := by simp [traceWorkspace, frame.stack]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [same]
    exact ⟨wh.readable.valid, fun p inside =>
      Crypto.BlsFp2SignBit.ARM64.keeps_readable path p 1 (wh.readable.read p inside)⟩
  · rw [work, same]; exact wh.independent
  · unfold scalarValue
    rw [same]
    have agree := read_limbs_on wh.readable.valid (fun p inside =>
      outside p (fun hit => wh.independent p ⟨hit, inside⟩)) 0 (by decide : 0 + 32 ≤ 32)
    simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at agree
    rw [agree]

theorem WithScalar.read_word {s : State} (h : WithScalar s) (i : Fin 256) :
    s.mem.canRead (scalarAddr s i) 8 = true := by
  have fits : 8 * (i.val / 64) + 8 ≤ (scalarRegion s).bytes := by
    change _ ≤ 32
    have := i.isLt
    omega
  exact caller_region_read _ _ h.readable.valid h.readable.read _ _ fits

theorem select_input {base : BitVec 64} {s : State} (w : Work base s) (bit : Bool)
    (cursor : s.readReg64 .x9 = 0#64) (mask : s.readReg64 .x10 = if bit then -1#64 else 0#64)
    (alternate : s.readReg64 .x11 = s.sp + 96#64) :
    SelectInput s bit := by
  have old : (pointSlot s 0).base = s.sp := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using slot_base s 0
  have new : (pointSlot s 96).base = s.sp + 96#64 := slot_base s 96
  have common (i : Fin 12) : 8 * i.val + 8 ≤ 96 := by have := i.isLt; omega
  have before := read_slot w 544 96 (by decide)
  have replacement := read_slot w 640 96 (by decide)
  have final := write_slot w 544 96 (by decide)
  refine ⟨w.aligned, cursor, mask, ?_, alternate, ?_, ?_⟩
  · intro i
    have access := caller_region_read _ _ before.valid before.read (8 * i.val) 8 (common i)
    change s.mem.canRead ((pointSlot s 0).base + _) 8 = true at access
    rwa [old] at access
  · intro i
    have access := caller_region_read _ _ replacement.valid replacement.read (8 * i.val) 8 (common i)
    change s.mem.canRead ((pointSlot s 96).base + _) 8 = true at access
    rw [new, BitVec.add_assoc, BitVec.add_comm (96#64)] at access
    exact access
  · intro i
    have access := caller_region_write _ _ final.valid final.write (8 * i.val) 8 (common i)
    change s.mem.canWrite ((pointSlot s 0).base + _) 8 = true at access
    rwa [old] at access

private theorem selection_coordinates (s : State) (bit : Bool) (ready : SelectInput s bit) :
    accumulator (selectPrefix s 12) = if bit then alternate s else accumulator s := by
  have e := selectPrefix_effect s bit ready 12 (by decide)
  have w0 : (selectPrefix s 12).mem.read64 (s.sp + 0#64) =
      s.mem.read64 (s.sp + 0#64 + if bit then 96#64 else 0#64) := selectPrefix_word s bit ready 0
  have w1 : (selectPrefix s 12).mem.read64 (s.sp + 8#64) =
      s.mem.read64 (s.sp + 8#64 + if bit then 96#64 else 0#64) := selectPrefix_word s bit ready 1
  have w2 : (selectPrefix s 12).mem.read64 (s.sp + 16#64) =
      s.mem.read64 (s.sp + 16#64 + if bit then 96#64 else 0#64) := selectPrefix_word s bit ready 2
  have w3 : (selectPrefix s 12).mem.read64 (s.sp + 24#64) =
      s.mem.read64 (s.sp + 24#64 + if bit then 96#64 else 0#64) := selectPrefix_word s bit ready 3
  have w4 : (selectPrefix s 12).mem.read64 (s.sp + 32#64) =
      s.mem.read64 (s.sp + 32#64 + if bit then 96#64 else 0#64) := selectPrefix_word s bit ready 4
  have w5 : (selectPrefix s 12).mem.read64 (s.sp + 40#64) =
      s.mem.read64 (s.sp + 40#64 + if bit then 96#64 else 0#64) := selectPrefix_word s bit ready 5
  have w6 : (selectPrefix s 12).mem.read64 (s.sp + 48#64) =
      s.mem.read64 (s.sp + 48#64 + if bit then 96#64 else 0#64) := selectPrefix_word s bit ready 6
  have w7 : (selectPrefix s 12).mem.read64 (s.sp + 56#64) =
      s.mem.read64 (s.sp + 56#64 + if bit then 96#64 else 0#64) := selectPrefix_word s bit ready 7
  have w8 : (selectPrefix s 12).mem.read64 (s.sp + 64#64) =
      s.mem.read64 (s.sp + 64#64 + if bit then 96#64 else 0#64) := selectPrefix_word s bit ready 8
  have w9 : (selectPrefix s 12).mem.read64 (s.sp + 72#64) =
      s.mem.read64 (s.sp + 72#64 + if bit then 96#64 else 0#64) := selectPrefix_word s bit ready 9
  have w10 : (selectPrefix s 12).mem.read64 (s.sp + 80#64) =
      s.mem.read64 (s.sp + 80#64 + if bit then 96#64 else 0#64) := selectPrefix_word s bit ready 10
  have w11 : (selectPrefix s 12).mem.read64 (s.sp + 88#64) =
      s.mem.read64 (s.sp + 88#64 + if bit then 96#64 else 0#64) := selectPrefix_word s bit ready 11
  rw [BitVec.add_zero] at w0
  unfold accumulator alternate PointAdd.ARM64.readPoint
  rw [e.stack]
  cases bit <;> simp only [Bool.false_eq_true, ↓reduceIte, readLimbs, BitVec.add_assoc, BitVec.add_zero,
    show 32#64 + 8#64 = 40#64 from rfl, show 32#64 + 16#64 = 48#64 from rfl,
    show 32#64 + 24#64 = 56#64 from rfl, show 64#64 + 8#64 = 72#64 from rfl,
    show 64#64 + 16#64 = 80#64 from rfl, show 64#64 + 24#64 = 88#64 from rfl,
    w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11] <;> rfl

private theorem select_memory_outside {base : BitVec 64} {s : State} {bit : Bool} (w : Work base s)
    (ready : SelectInput s bit) (p : BitVec 64) (outside : ¬(pointSlot s 0).Contains p) :
    (selectPrefix s 12).mem.cells p = s.mem.cells p := by
  rw [(selectPrefix_effect s bit ready 12 (by decide)).memory]
  have access := read_slot w 544 96 (by decide)
  have delta := caller_outside_delta (pointSlot s 0) access.valid p outside
  have baseEq : (pointSlot s 0).base = s.sp := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using slot_base s 0
  rw [baseEq] at delta
  exact writeWords_outside _ _ _ 12 p delta

structure Selected (base : BitVec 64) (s t : State) (i : Fin 256) : Prop where
  pc : t.pc = if 0 < i.val then base + 160#64 else base + 260#64
  out : accumulator t = if !(scalarValue s).testBit i.val then alternate s else accumulator s
  stack : t.sp = s.sp
  output : t.readReg64 .x19 = s.readReg64 .x19
  scalar : t.readReg64 .x20 = s.readReg64 .x20
  table : t.readReg64 .x28 = s.readReg64 .x28
  counter : t.readReg64 .x21 = s.readReg64 .x21 - 1#64
  live : t.status = .Running
  frame : ∀ p, ¬(pointSlot s 0).Contains p → t.mem.cells p = s.mem.cells p

def examined (s : State) := runDecoded examineBit s
def masked (s : State) := runDecoded maskCode (examined s)
def chosen (s : State) := selectPrefix (masked s) 12

def selectRound (s : State) : State := afterMulLatch (chosen s)

def selectRoundEvents (s : State) : List InstructionObservation :=
  ((decodedEvents examineBit s ++ decodedEvents maskCode (examined s)) ++ selectEvents (masked s) 12) ++
    decodedEvents mulLatch (chosen s)

theorem selectRound_length (s : State) : (selectRoundEvents s).length = 117 := by
  have length (t : State) (n : Nat) : (selectEvents t n).length = 9 * n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [selectEvents, List.length_append, ih, Crypto.HMACSHA256.ARM64.decodedEvents_length]
      change 9 * n + 9 = 9 * (n+1)
      omega
  simp only [selectRoundEvents, List.length_append, Crypto.HMACSHA256.ARM64.decodedEvents_length, length]
  rfl

theorem select_round {base : BitVec 64} {s : State} (w : Work base s) (scalar : WithScalar s)
    (i : Fin 256) (pc : s.pc = base + 188#64)
    (counter : s.readReg64 .x21 = BitVec.ofNat 64 i.val) :
    LinkedExecution (imageAt base) s (selectRoundEvents s) (selectRound s) ∧
      Selected base s (selectRound s) i := by
  let e := examined s
  let m := masked s
  let o := chosen s
  have input := scalar.read_word i
  have probe : Inspected s e i := inspect_effect s i counter input
  have mask : MaskView e m := mask_effect e
  let bit := !(scalarValue s).testBit i.val
  have maskValue : m.readReg64 .x10 = if bit then -1#64 else 0#64 := by rw [mask.mask, probe.value]; rfl
  have pathProbe := inspect_replay i pc (w.loaded .main) w.active counter input
  have epc : e.pc = base + 200#64 := by rw [probe.pc, pc, BitVec.add_assoc]; rfl
  have pathMask := mask_replay epc (pathProbe.keeps_code (w.loaded .main)) (probe.status.trans w.active)
  have pathStart := pathProbe.append pathMask
  have mMemory : m.mem = s.mem := mask.mem.trans probe.memory
  have mStack : m.sp = s.sp := mask.stack.trans probe.stack
  have mLive : m.status = .Running := mask.status.trans (probe.status.trans w.active)
  have wm : Work base m := w.kept pathStart mStack mLive (fun p _ => congrArg (fun mem : Arm64.Memory => mem.cells p) mMemory)
  have ready := select_input wm bit mask.cursor maskValue mask.alternate
  have mpc : m.pc = base + 216#64 := by rw [mask.pc, epc, BitVec.add_assoc]; rfl
  have pathSelect := select_replay m bit ready mpc (wm.loaded .main) mLive 12 (by decide)
  have selected : SelectPrefixView m o 12 bit := selectPrefix_effect m bit ready 12 (by decide)
  have afterPc : o.pc = base + 252#64 := by rw [selected.pc, mpc, if_neg (by decide), BitVec.add_assoc]; rfl
  have oldCounter : o.readReg64 .x21 = s.readReg64 .x21 := selected.index.trans (mask.index.trans probe.counter)
  have pathLatch := latch_replay i afterPc (pathSelect.keeps_code (wm.loaded .main)) (selected.status.trans mLive)
    (oldCounter.trans counter)
  have latch := mulLatch_effect o i (oldCounter.trans counter)
  have path := (pathStart.append pathSelect).append pathLatch
  have mSlot : pointSlot m 0 = pointSlot s 0 := by simp [pointSlot, traceWorkspace, mStack]
  have result : accumulator o = if bit then alternate s else accumulator s := by
    rw [show accumulator o = _ from selection_coordinates m bit ready]
    simp [alternate, accumulator, PointAdd.ARM64.readPoint, mMemory, mStack]
  have keepSP : (selectRound s).sp = s.sp := latch.sp.trans (selected.stack.trans mStack)
  refine ⟨path, ?_⟩
  refine ⟨?_, ?_, keepSP, ?_, ?_, ?_, latch.counter.trans (congrArg (fun v => v - 1#64) oldCounter),
    latch.status.trans (selected.status.trans mLive), ?_⟩
  · rw [show (selectRound s).pc = _ from latch.pc, afterPc]
    split <;> bv_omega
  · change accumulator (selectRound s) = _
    unfold accumulator PointAdd.ARM64.readPoint at result ⊢
    rw [show (selectRound s).mem = o.mem from latch.mem, show (selectRound s).sp = o.sp from latch.sp]
    exact result
  · exact latch.result.trans (selected.output.trans (mask.output.trans probe.destination))
  · exact latch.scalar.trans (selected.scalar.trans (mask.scalar.trans probe.scalar))
  · exact latch.pool.trans (selected.pool.trans (mask.pool.trans probe.pool))
  · intro p out
    rw [show (selectRound s).mem = o.mem from latch.mem]
    exact (select_memory_outside wm ready p (mSlot.symm ▸ out)).trans
      (congrArg (fun mem : Arm64.Memory => mem.cells p) mMemory)

end Crypto.Secp256k1.PointMul.ARM64
