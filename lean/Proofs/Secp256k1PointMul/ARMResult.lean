import Proofs.Secp256k1PointMul.ARMEnter
import Proofs.Secp256k1PointMul.ARMReturn
import Proofs.Secp256k1PointMul.ARMOutput

namespace Crypto.Secp256k1.PointMul.ARM64

open Arm64 (State Memory)
open Crypto.Baseline (Region)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ARM64.Imported (InstructionObservation runDecoded caller_region_read)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint disjoint_subsets)
open Crypto.HMACSHA256.ARM64 (decodedEvents savedRegister frameMem writeWords_word)
open Crypto.Poly1305.ARM64 (callerLeave)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PointLoad (read_word_on)
open Crypto.P256.PointLoad.ARM64 (Writable)

set_option maxRecDepth 18000
set_option maxHeartbeats 14000000

private theorem output_slot (s t : State) (h : t.readReg64 .x19 = (outputBuffer s).base) (i : Fin 3) :
    toCoordinate t i = regionSlice (outputBuffer s) (32 * i.val) 32 := by
  simp [toCoordinate, regionSlice, h]

private theorem local_result_slot (t : State) (i : Fin 3) :
    fromLocal t i = regionSlice (traceWorkspace t) (544 + 32 * i.val) 32 :=
  congrArg (fun v => (⟨v, 32⟩ : Region)) (slot_base t (32 * i.val)).symm

theorem Invocation.finish_frame {base : BitVec 64} {s t : State} {events} (c : Invocation base s)
    (path : LinkedExecution (imageAt base) s events t) (work : Work base t)
    (output : t.readReg64 .x19 = (outputBuffer s).base)
    (frame : traceWorkspace t = regionSlice (callerStack s) 0 832) : OutputFrame t := by
  have fit (i : Fin 3) : 32 * i.val + 32 ≤ (outputBuffer s).bytes := by
    change _ ≤ 96
    have := i.isLt
    omega
  have space (i : Fin 3) : 544 + 32 * i.val + 32 ≤ (traceWorkspace t).bytes := by
    change _ ≤ 832
    have := i.isLt
    omega
  have target : Writable t.mem (outputBuffer s) :=
    ⟨c.output.valid, fun p hit => (Crypto.BlsFp2SignBit.ARM64.keeps_writable path p 1).trans
      (c.output.write p hit)⟩
  constructor
  · intro i
    rw [output_slot s t output]
    exact regionSlice_valid _ _ _ c.output.valid (fit i)
  · intro i
    rw [local_result_slot]
    exact regionSlice_valid _ _ _ work.readable.valid (space i)
  · intro i
    rw [local_result_slot]
    exact PointDouble.ARM64.read_block _ _ work.readable _ (space i)
  · intro i
    rw [output_slot s t output]
    exact PointDouble.ARM64.write_block _ _ target _ (fit i)
  · intro i j
    rw [output_slot s t output, local_result_slot]
    exact disjoint_subsets (fun p hit => c.stackOutput p ⟨hit.2, hit.1⟩)
      (regionSlice_inside _ _ _ c.output.valid (fit i)) (fun p hit => by
        apply regionSlice_inside _ _ _ c.stackRead.valid (by change 0 + 832 ≤ 928; decide)
        rw [← frame]
        exact regionSlice_inside _ _ _ work.readable.valid (space j) p hit)
  · intro i j different
    rw [output_slot s t output, output_slot s t output]
    rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun same => different (Fin.ext same)) with before | after
    · exact regionSlices_disjoint _ _ _ _ _ c.output.valid (by omega) (fit j)
    · intro p hit
      exact regionSlices_disjoint _ _ _ _ _ c.output.valid (by omega) (fit i) p ⟨hit.2, hit.1⟩

private theorem status_loop {base : BitVec 64} {n : Nat} {s t : State} {events}
    (run : LoopTranscript base n s t events) (pos : n ≠ 0) : t.readReg64 .x0 = 0#64 := by
  induction run with
  | done => contradiction
  | @step n s m t first rest cycle tail ih =>
    cases n with
    | succ => exact ih (by omega)
    | zero =>
      cases tail
      exact cycle.success

private theorem result_status (s : State) :
    (closeFrame (runDecoded copyResult s)).readReg64 .x0 = s.readReg64 .x0 := by
  have stores := Crypto.AES128CTR.ARM64.decoded_register_frame (fun r => r == 0)
    copyResult s (by decide +kernel)
  have leaves := Crypto.AES128CTR.ARM64.decoded_register_frame (fun r => r == 0)
    (Crypto.Poly1305.ARM64.callerLeave 288) (runDecoded copyResult s) (by decide +kernel)
  exact (leaves.regs 0 (by decide)).trans (stores.regs 0 (by decide))

structure Result (s t : State) (scalar : Nat) (point : Point) : Prop where
  result : PointAdd.ARM64.readPoint t (outputBuffer s).base = residues (reference scalar point)
  pc : t.pc = s.readReg64 .lr
  stack : t.sp = s.sp
  saved : ∀ i : Fin 12, t.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)
  live : t.status = .Running
  success : t.readReg64 .x0 = 0#64
  outside : ∀ p, ¬(callerStack s).Contains p → ¬(outputBuffer s).Contains p → t.mem.cells p = s.mem.cells p

structure FullTranscript (base : BitVec 64) (s : State) (events : List InstructionObservation) : Prop where
  phases : ∃ mid outputEvents loopEvents closingEvents,
    LoopTranscript base 256 (enteredLoop s) mid loopEvents ∧
    LoopFrame (enteredLoop s) mid ∧ mid.pc = base + 260#64 ∧ (runDecoded copyResult mid).status = .Running ∧
    outputEvents = decodedEvents copyResult mid ∧
    closingEvents = exitEvents (base + 332#64) (s.sp - 384#64) (s.readReg64 .lr) ∧
    events = ((entryEvents s ++ loopEvents) ++ outputEvents) ++ closingEvents

theorem Invocation.execute {base : BitVec 64} {s : State} (c : Invocation base s) (point : Point)
    (input : PointAdd.ARM64.readPoint s (inputBuffer s).base = residues point) :
    ∃ t events, LinkedExecution (imageAt base) s events t ∧
      Result s t (readLimbs s.mem (scalarBuffer s).base).value point ∧
      events.length ≤ 4460354 ∧ FullTranscript base s events := by
  obtain ⟨opening, started⟩ := c.start point input
  obtain ⟨mid, loopEvents, loop, done, middle, bound, transcript⟩ := started.loop.execute (by decide)
  have upto := opening.append loop
  have middleSp : mid.sp = s.sp - 384#64 := middle.stack.trans started.stack
  have output : mid.readReg64 .x19 = (outputBuffer s).base := middle.output.trans started.output
  have workspace : traceWorkspace mid = regionSlice (callerStack s) 0 832 := by
    unfold traceWorkspace callerStack Crypto.HMACSHA256.stackRegion regionSlice
    rw [middleSp, BitVec.add_zero]
    congr 1
    bv_omega
  have frame := c.finish_frame upto done.work output workspace
  let written := runDecoded copyResult mid
  obtain ⟨values, newPC, newLive, newOutput, newStack⟩ := output_copy mid frame
  have writtenLive : written.status = .Running := newLive.trans done.work.active
  have atOutput : mid.pc = base + 260#64 := done.pc
  have writes := fragment output_instructions atOutput (done.work.loaded .main) writtenLive
  have writtenPC : written.pc = base + 332#64 := by rw [newPC, atOutput, BitVec.add_assoc]; rfl
  have writtenSP : written.sp = s.sp - 384#64 := newStack.trans middleSp
  have beforeReturn := upto.append writes
  have returnBase : written.sp + 288#64 = (savedRegion s).base := by
    rw [writtenSP, saved_base]
    bv_omega
  have returnWindow : (savedRegion s).Valid :=
    regionSlice_valid _ _ _ c.stackRead.valid (by change 832 + 96 ≤ 928; decide)
  have canRead (i : Fin 12) :
      written.mem.canRead (written.sp + 288#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [returnBase, savedRegion, regionSlice, BitVec.add_assoc, ← BitVec.ofNat_add]
    have fit : 832 + 8 * i.val + 8 ≤ (callerStack s).bytes := by
      have := i.isLt
      change _ ≤ 928
      omega
    exact caller_region_read _ _ c.stackRead.valid
      (fun p inside => Crypto.BlsFp2SignBit.ARM64.keeps_readable beforeReturn p 1 (c.stackRead.read p inside))
      _ _ fit
  have stillSaved (p : BitVec 64) (atSave : (savedRegion s).Contains p) :
      written.mem.cells p = (frameMem s 96#64).cells p := by
    have inside : (callerStack s).Contains p :=
      regionSlice_inside _ _ _ c.stackRead.valid (by change 832 + 96 ≤ 928; decide) _ atSave
    have awayOutput (i : Fin 3) : ¬(toCoordinate mid i).Contains p := by
      rw [output_slot s mid output]
      intro hit
      have fit : 32 * i.val + 32 ≤ (outputBuffer s).bytes := by
        have := i.isLt
        change _ ≤ 96
        omega
      exact c.stackOutput p ⟨inside, regionSlice_inside _ _ _ c.output.valid fit _ hit⟩
    have awayWork : ¬(traceWorkspace (enteredLoop s)).Contains p := by
      rw [← show traceWorkspace mid = traceWorkspace (enteredLoop s) from by simp [traceWorkspace, middle.stack], workspace]
      exact fun hit => regionSlices_disjoint _ _ _ _ _ c.stackRead.valid (by decide : 0 + 832 ≤ 832)
        (by change 832 + 96 ≤ 928; decide) p ⟨hit, atSave⟩
    exact (output_keeps_outside mid frame p awayOutput).trans ((middle.outside p awayWork).trans (started.saved p atSave))
  have word (i : Fin 12) :
      written.mem.read64 (written.sp + 288#64 + BitVec.ofNat 64 (8 * i.val)) = s.readReg64 (savedRegister i.val) := by
    have fits : 8 * i.val + 8 ≤ (savedRegion s).bytes := by
      have := i.isLt
      change _ ≤ 96
      omega
    rw [returnBase, read_word_on returnWindow stillSaved _ fits, saved_base, frameMem]
    exact writeWords_word _ _ _ 12 i.val i.isLt (by decide)
  have link : written.mem.read64 (written.sp + 296#64) = s.readReg64 .lr := by
    have result := word 1
    rw [BitVec.add_assoc] at result
    exact result
  have aligned : ((written.sp + 288#64) &&& 15#64 == 0#64) = true := by
    rw [returnBase, saved_base]
    exact beq_iff_eq.mpr (aligned_saves c.aligned)
  obtain ⟨closingEvents, closing, closed, closeLen, closeTrace⟩ :=
    close_frame written writtenPC (writes.keeps_code (done.work.loaded .main)) writtenLive aligned canRead
  have finalTrace : closingEvents = exitEvents (base + 332#64) (s.sp - 384#64) (s.readReg64 .lr) := by
    have savedLink : written.mem.read64 (written.sp + 288#64 + 8#64) = s.readReg64 .lr := by
      simpa only [BitVec.add_assoc] using link
    rw [closeTrace, closing_trace written aligned canRead, writtenPC, savedLink, writtenSP]

  have originalOut (i : Fin 3) : (toCoordinate written i).base = (outputBuffer s).base + BitVec.ofNat 64 (32 * i.val) :=
    congrArg Region.base (output_slot s written (newOutput.trans output) i)
  have copiedOutput : PointAdd.ARM64.readPoint written (outputBuffer s).base = accumulator mid := by
    have zero := values 0
    have one := values 1
    have two := values 2
    rw [originalOut] at zero one two
    unfold fromLocal at zero one two
    simp only [Fin.val_zero, Nat.mul_zero, BitVec.add_zero, Fin.val_one, Nat.mul_one] at zero one two
    unfold accumulator PointAdd.ARM64.readPoint
    change (⟨_, _, _⟩ : PointAdd.Point Nat) = ⟨_, _, _⟩
    rw [zero, one, show readLimbs written.mem ((outputBuffer s).base + 64#64) = readLimbs mid.mem (mid.sp + 64#64) from two]
  have outputView : PointAdd.ARM64.readPoint (closeFrame written) (outputBuffer s).base =
      residues (reference (readLimbs s.mem (scalarBuffer s).base).value point) := by
    unfold PointAdd.ARM64.readPoint at copiedOutput ⊢
    rw [closed.memory]
    exact copiedOutput.trans done.accumulatorRead
  refine ⟨closeFrame written, _, beforeReturn.append closing, ?_, ?_,
    ⟨mid, _, loopEvents, closingEvents, transcript, middle, atOutput, writtenLive, rfl, finalTrace, rfl⟩⟩
  · exact ⟨outputView, closed.pc.trans link, by rw [closed.stack, writtenSP, BitVec.sub_add_cancel],
      fun i => (closed.registers i).trans (word i), closed.status,
      (result_status mid).trans (status_loop transcript (by decide)), fun p stackAway outputAway => by
        rw [closed.memory]
        have toAway (i : Fin 3) : ¬(toCoordinate mid i).Contains p := by
          rw [output_slot s mid output]
          exact fun hit => outputAway (regionSlice_inside _ _ _ c.output.valid
            (by have := i.isLt; change 32 * i.val + 32 ≤ 96; omega) p hit)
        have localAway : ¬(traceWorkspace (enteredLoop s)).Contains p := by
          rw [← show traceWorkspace mid = traceWorkspace (enteredLoop s) from by simp [traceWorkspace, middle.stack], workspace]
          exact fun hit => stackAway (regionSlice_inside _ _ _ c.stackRead.valid (by change 0 + 832 ≤ 928; decide) p hit)
        exact (output_keeps_outside mid frame p toAway).trans ((middle.outside p localAway).trans (started.outside p stackAway))⟩
  · rw [List.length_append, List.length_append, List.length_append, entryEvents_length,
      Crypto.HMACSHA256.ARM64.decodedEvents_length, closeLen]
    change 40 + loopEvents.length + 18 + 8 ≤ 4460354
    omega

end Crypto.Secp256k1.PointMul.ARM64
