import Proofs.Secp256k1PointMul.ARMSeedState

namespace Crypto.Secp256k1.PointMul.ARM64

open Arm64 (State Memory)
open Crypto.Baseline (Region)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ARM64.Imported (InstructionObservation runDecoded)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (decodedEvents frameMem)
open Crypto.Poly1305.ARM64 (callerEnter)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PointLoad (read_limbs_on)

set_option maxRecDepth 18000
set_option maxHeartbeats 11000000

def copiedState (s : State) := runDecoded copyBase (openFrame s)
def enteredLoop (s : State) := runDecoded seed (copiedState s)

def entryEvents (s : State) : List InstructionObservation :=
  (decodedEvents (callerEnter 288 ++ setup) s ++ decodedEvents copyBase (openFrame s)) ++
    decodedEvents seed (copiedState s)

theorem entryEvents_length (s : State) : (entryEvents s).length = 40 := by
  simp only [entryEvents, List.length_append, Crypto.HMACSHA256.ARM64.decodedEvents_length]
  rfl

structure Started (base : BitVec 64) (s t : State) (point : Point) : Prop where
  loop : LoopState base t (readLimbs s.mem (scalarBuffer s).base).value point infinity 256
  stack : t.sp = s.sp - 384#64
  output : t.readReg64 .x19 = (outputBuffer s).base
  scalar : t.readReg64 .x20 = (scalarBuffer s).base
  saved : ∀ p, (savedRegion s).Contains p → t.mem.cells p = (frameMem s 96#64).cells p
  outside : ∀ p, ¬(callerStack s).Contains p → t.mem.cells p = s.mem.cells p

theorem Invocation.start {base : BitVec 64} {s : State} (c : Invocation base s) (point : Point)
    (input : PointAdd.ARM64.readPoint s (inputBuffer s).base = residues point) :
    LinkedExecution (imageAt base) s (entryEvents s) (enteredLoop s) ∧ Started base s (enteredLoop s) point := by
  let a := openFrame s
  let b := copiedState s
  let t := enteredLoop s
  obtain ⟨prologue, opened⟩ := c.opening
  obtain ⟨aWork, aScalar, aValue, aOne⟩ := c.open_work opened prologue
  have frame := c.input_frame opened prologue
  have copied : InputCopied a b := read_input a frame
  have copiedPath := fragment base_copy_checked opened.pc (aWork.loaded .main) (copied.status.trans opened.live)
  have copyOutside (p : BitVec 64) (away : ¬(traceWorkspace a).Contains p) :
      b.mem.cells p = a.mem.cells p := by
    apply input_keeps_outside a frame p
    intro i hit
    apply away
    have loc : initialLocal a i = regionSlice (traceWorkspace a) (736 + 32 * i.val) 32 := by
      have num : 736 + 32 * i.val = 544 + (192 + 32 * i.val) := by omega
      rw [num]
      exact congrArg (fun v => (⟨v, 32⟩ : Region)) (slot_base a (192 + 32 * i.val)).symm
    have fit : 736 + 32 * i.val + 32 ≤ (traceWorkspace a).bytes := by
      have := i.isLt
      change _ ≤ 832
      omega
    exact regionSlice_inside _ _ _ aWork.readable.valid fit p (loc ▸ hit)
  have bTableAgree : ∀ p, (constants base).Contains p → b.mem.cells p = a.mem.cells p :=
    fun p hit => copyOutside p (fun inside => aWork.apart p ⟨inside, hit⟩)
  have bWork : Work base b := aWork.kept copiedPath copied.stack (copied.status.trans opened.live) bTableAgree
  have bScalar : WithScalar b := by
    have sr : scalarRegion b = scalarRegion a := by simp [scalarRegion, copied.scalar]
    have wr : traceWorkspace b = traceWorkspace a := by simp [traceWorkspace, copied.stack]
    refine ⟨?_, ?_⟩
    · rw [sr]
      exact ⟨aScalar.readable.valid, fun p h => Crypto.BlsFp2SignBit.ARM64.keeps_readable copiedPath p 1
        (aScalar.readable.read p h)⟩
    · rw [wr, sr]; exact aScalar.independent
  have bValue : scalarValue b = scalarValue a := by
    unfold scalarValue
    rw [show scalarRegion b = scalarRegion a by simp [scalarRegion, copied.scalar]]
    have value := read_limbs_on aScalar.readable.valid (fun p h =>
      copyOutside p (fun inside => aScalar.independent p ⟨inside, h⟩)) 0 (by decide : 0 + 32 ≤ 32)
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using congrArg
      Crypto.P256.ModAdd.Words.value value
  have bPC : b.pc = base + 116#64 := by rw [copied.pc, opened.pc, BitVec.add_assoc]; rfl
  have bPool := copied.modulus.trans opened.table
  have bOne (i : Fin 3) :
      readLimbs b.mem (initialLocal b i).base =
        readLimbs s.mem ((inputBuffer s).base + BitVec.ofNat 64 (32 * i.val)) := by
    have address : initialCoordinate a i = regionSlice (inputBuffer s) (32 * i.val) 32 := by
      simp [initialCoordinate, regionSlice, show a.readReg64 .x0 = (inputBuffer s).base from opened.input]
    have fit : 32 * i.val + 32 ≤ (inputBuffer s).bytes := by
      have := i.isLt
      change _ ≤ 96
      omega
    rw [copied.values i, address]
    exact read_limbs_on c.input.valid (opened.keeps_shared c c.stackInput) _ fit
  have bPoint : copiedBase b = residues point := by
    have r0 : readLimbs b.mem (b.sp + 192#64) = readLimbs s.mem ((inputBuffer s).base + 0#64) := bOne 0
    have r1 : readLimbs b.mem (b.sp + 224#64) = readLimbs s.mem ((inputBuffer s).base + 32#64) := bOne 1
    have r2 : readLimbs b.mem (b.sp + 256#64) = readLimbs s.mem ((inputBuffer s).base + 64#64) := bOne 2
    rw [BitVec.add_zero] at r0
    unfold copiedBase PointAdd.ARM64.readPoint
    rw [BitVec.add_assoc, BitVec.add_assoc]
    change (⟨(readLimbs b.mem (b.sp + 192#64)).value,
      (readLimbs b.mem (b.sp + 224#64)).value, (readLimbs b.mem (b.sp + 256#64)).value⟩ :
      PointAdd.Point Nat) = _
    rw [r0, r1, r2]
    exact input
  have bOneValue : (readLimbs b.mem (b.readReg64 .x28 + 40#64)).value = infinity.y.raw.val := by
    rw [bPool, read_limbs_on aWork.table.valid bTableAgree 40 (by decide : 40 + 32 ≤ 304)]
    exact aOne
  obtain ⟨seedPath, seeded⟩ := bWork.seed bPC bPool
  have after : t.sp = s.sp - 384#64 := seeded.stack.trans (copied.stack.trans opened.stack)
  have seedOutside (p : BitVec 64) (outside : ¬(traceWorkspace b).Contains p) :
      t.mem.cells p = b.mem.cells p :=
    seeded.outside bWork p (fun hit => outside
      (regionSlice_inside _ _ _ bWork.readable.valid (by change 544 + 96 ≤ 832; decide) p hit))
  have tWork := bWork.kept seedPath seeded.stack (seeded.live.trans bWork.active) (fun p hit =>
    seedOutside p (fun inside => bWork.apart p ⟨inside, hit⟩))
  have port : scalarRegion t = scalarRegion b := by simp [scalarRegion, show t.readReg64 .x20 = b.readReg64 .x20 from seeded.scalar]
  have workEq : traceWorkspace t = traceWorkspace b := by simp [traceWorkspace, show t.sp = b.sp from seeded.stack]
  have tScalar : WithScalar t := by
    refine ⟨?_, ?_⟩
    · rw [port]
      exact ⟨bScalar.readable.valid, fun p hit =>
        Crypto.BlsFp2SignBit.ARM64.keeps_readable seedPath p 1 (bScalar.readable.read p hit)⟩
    · rw [workEq, port]; exact bScalar.independent
  have tValue : scalarValue t = scalarValue b := by
    unfold scalarValue
    rw [port]
    have value := read_limbs_on bScalar.readable.valid (fun p h =>
      seedOutside p (fun inside => bScalar.independent p ⟨inside, h⟩)) 0 (by decide : 0 + 32 ≤ 32)
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using congrArg
      Crypto.P256.ModAdd.Words.value value
  have tBase : copiedBase t = copiedBase b := by
    change PointAdd.ARM64.readPoint t (t.sp + 192#64) = _
    rw [show t.sp = b.sp from seeded.stack]
    exact keep_point (read_slot bWork 736 96 (by decide)).valid (fun p hit =>
      seeded.outside bWork p (fun wrote => regionSlices_disjoint _ _ _ _ _ bWork.readable.valid
        (by change 544 + 96 ≤ 736; decide) (by change 736 + 96 ≤ 832; decide) p ⟨wrote, hit⟩))
  have initial : LoopState base t (readLimbs s.mem (scalarBuffer s).base).value point infinity 256 := by
    refine ⟨tWork, tScalar, tValue.trans (bValue.trans aValue), tBase.trans bPoint, seeded.accumulator bWork bOneValue,
      seeded.index, ?_⟩
    rw [show t.pc = b.pc + 44#64 from seeded.pc, bPC, BitVec.add_assoc]
    rfl
  have wA := low_workspace opened
  have wB : traceWorkspace b = traceWorkspace a := by simp [traceWorkspace, copied.stack]
  have copySeedAgree (p : BitVec 64) (away : ¬(traceWorkspace a).Contains p) :
      t.mem.cells p = a.mem.cells p :=
    (seedOutside p (wB.symm ▸ away)).trans (copyOutside p away)
  refine ⟨(prologue.append copiedPath).append seedPath, initial, after,
    seeded.output.trans (copied.output.trans opened.output),
    seeded.scalar.trans (copied.scalar.trans opened.scalar), ?_, ?_⟩
  · intro p saved
    have outside : ¬(traceWorkspace a).Contains p := by
      rw [wA]
      exact fun overlap => regionSlices_disjoint _ _ _ _ _ c.stackRead.valid
        (by decide : 0 + 832 ≤ 832) (by change 832 + 96 ≤ 928; decide) p ⟨overlap, saved⟩
    exact (copySeedAgree p outside).trans (congrArg (fun m : Memory => m.cells p) opened.memory)
  · intro p away
    have outside : ¬(traceWorkspace a).Contains p := by
      rw [wA]
      exact fun overlap => away (regionSlice_inside _ _ _ c.stackRead.valid (by change 0 + 832 ≤ 928; decide) p overlap)
    exact (copySeedAgree p outside).trans (opened.keeps c.stackRead.valid p (fun saved =>
      away (regionSlice_inside _ _ _ c.stackRead.valid (by change 832 + 96 ≤ 928; decide) p saved)))

end Crypto.Secp256k1.PointMul.ARM64
