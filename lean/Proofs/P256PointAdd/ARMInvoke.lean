import Proofs.P256PointAdd.ARMFinishInvoke

namespace Crypto.P256.PointAdd.ARM64

open EthLib.Cryptography.Secp256r1 (Montgomery)

open Arm64 (State)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (runDecoded caller_outside_delta InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (frameMem savedRegister writeWords_outside decodedEvents)
open Crypto.Poly1305.ARM64 (callerEnter)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PointLoad (read_limbs_on)

set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

def residues (p : Point Montgomery) : Point Nat := ⟨p.x.raw.val, p.y.raw.val, p.z.raw.val⟩

private theorem input_fits_stack (i : Fin 6) : 32 * i.val + 32 ≤ 448 := by omega

private theorem output_fits (i : Fin 3) : 32 * i.val + 32 ≤ 96 := by omega

private theorem local_at_entry {base : BitVec 64} {s t : State} (opened : Opened (base := base) s t)
    (i : Fin 6) : initialLocal t i = regionSlice (stackBuffer s) (32 * i.val) 32 := by
  simp [initialLocal, stackBuffer, regionSlice, opened.stack]

private theorem output_at_entry {s t : State} (output : t.readReg64 .x19 = (outputBuffer s).base)
    (i : Fin 3) : toCoordinate t i = regionSlice (outputBuffer s) (32 * i.val) 32 := by
  simp [toCoordinate, output, regionSlice]

private theorem returned_zero {base : BitVec 64} {indices : List CallIndex} {s t : State} {events}
    (run : CallSequence base indices s events t) (nonempty : indices ≠ []) : t.readReg64 .x0 = 0#64 := by
  induction run with
  | nil => exact False.elim (nonempty rfl)
  | @cons i remaining s t rest words geometry modulus head effect tail ih =>
    cases remaining with
    | nil => cases tail; exact effect.success
    | cons => exact ih (by simp)

private theorem result_status (s : State) :
    (closeFrame (runDecoded copyResult s)).readReg64 .x0 = s.readReg64 .x0 := by
  have stores := Crypto.AES128CTR.ARM64.decoded_register_frame (fun r => r == 0)
    copyResult s (by decide +kernel)
  have leaves := Crypto.AES128CTR.ARM64.decoded_register_frame (fun r => r == 0)
    (Crypto.Poly1305.ARM64.callerLeave 448) (runDecoded copyResult s) (by decide +kernel)
  exact (leaves.regs 0 (by decide)).trans (stores.regs 0 (by decide))

structure Result (s t : State) (first second : Point Montgomery) : Prop where
  output : readPoint t (outputBuffer s).base = residues (reference first second)
  stack : t.sp = s.sp
  returns : t.pc = s.readReg64 .lr
  registers : ∀ i : Fin 12, t.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)
  live : t.status = .Running
  success : t.readReg64 .x0 = 0#64
  frame : ∀ p, ¬(stackBuffer s).Contains p → ¬(outputBuffer s).Contains p → t.mem.cells p = s.mem.cells p

def copiedState (s : State) : State := runDecoded copyInput (openFrame s)

structure Phases (base : BitVec 64) (s calculated : State)
    (arithmeticEvents : List InstructionObservation) : Prop where
  opening : Opened (base := base) s (openFrame s)
  input : InputCopied (openFrame s) (copiedState s)
  resources : Resources base (copiedState s)
  arithmetic : CallSequence base (List.finRange 43) (copiedState s) arithmeticEvents calculated
  outputFrame : OutputFrame calculated
  outputPc : calculated.pc = base + 1048#64
  outputStatus : (runDecoded copyResult calculated).status = .Running

def Transcript (base : BitVec 64) (s : State) (events : List InstructionObservation) : Prop :=
  ∃ calculated arithmetic, Phases base s calculated arithmetic ∧
    events = decodedEvents (callerEnter 448 ++ setup) s ++ decodedEvents copyInput (openFrame s) ++ arithmetic ++
      decodedEvents copyResult calculated ++ exitEvents (base + 1120#64) (s.sp - 544#64) (s.readReg64 .lr)

/-- The linked ARM64 point-add invocation returns through the saved link,
    restores the ABI frame, and writes the canonical EthLib point. -/
theorem execute_invocation {base : BitVec 64} (s : State) (c : Invocation base s)
    (first second : Point Montgomery) (input : readPoint s (inputBuffer s).base = residues first)
    (secondInput : readPoint s (secondBuffer s).base = residues second) :
    ∃ t events, LinkedExecution (imageAt base) s events t ∧ Result s t first second ∧ events.length ≤ 9920 ∧ Transcript base s events := by
  obtain ⟨startupEvents, startup, opened, prologueCount, startTrace⟩ := open_frame s c.start (c.loaded .parent) c.live c.aligned c.saveAligned
    (writable_save c)
  let initial := openFrame s
  have initialFrame := open_input_frame c startup opened
  obtain ⟨inputEvents, inputPath, copied, inputCount, copyTrace⟩ := input_replay initial initialFrame opened.pc
    (startup.keeps_code (c.loaded .parent)) opened.status
  let ready := runDecoded copyInput initial
  have readyPath := startup.append inputPath
  have arithmeticPC : ready.pc = base + 188#64 := by
    rw [copied.pc, opened.pc, BitVec.add_assoc]
    rfl
  have work := ready_resources c startup opened inputPath copied
  have inputValue (i : Fin 6) : readLimbs initial.mem (initialCoordinate initial i).base =
      readLimbs s.mem ((coordinateBuffer s i).base + BitVec.ofNat 64 (32 * (i.val % 3))) := by
    rw [coordinate_at_entry opened]
    exact read_limbs_on (coordinate_readable c i).valid
      (open_keeps_shared c opened _ (coordinate_apart c i)) _ (coordinate_fits s i)
  have copyValue (i : Fin 6) := congrArg Words.value ((copied.values i).trans (inputValue i))
  have xCopy : values ready 0 = (readPoint s (inputBuffer s).base).x := by
    have firstValue := copyValue 0
    change values ready 0 = (readLimbs s.mem ((inputBuffer s).base + 0#64)).value at firstValue
    rw [BitVec.add_zero] at firstValue
    exact firstValue
  have secondXCopy : values ready 3 = (readPoint s (secondBuffer s).base).x := by
    have secondValue := copyValue 3
    change values ready 3 = (readLimbs s.mem ((secondBuffer s).base + 0#64)).value at secondValue
    rw [BitVec.add_zero] at secondValue
    exact secondValue
  have firstX : values ready 0 = first.x.raw.val := xCopy.trans (congrArg Point.x input)
  have firstY : values ready 1 = first.y.raw.val := (copyValue 1).trans (congrArg Point.y input)
  have firstZ : values ready 2 = first.z.raw.val := (copyValue 2).trans (congrArg Point.z input)
  have secondX : values ready 3 = second.x.raw.val := secondXCopy.trans (congrArg Point.x secondInput)
  have secondY : values ready 4 = second.y.raw.val := (copyValue 4).trans (congrArg Point.y secondInput)
  have secondZ : values ready 5 = second.z.raw.val := (copyValue 5).trans (congrArg Point.z secondInput)
  have b : values ready 14 = coefficient.raw.val := by
    have baseB : ready.readReg64 .x27 = (literals base).base + 272#64 :=
      (copied.coefficient.trans opened.coefficient).trans (by change base + 0xef0#64 = base + 0xde0#64 + 272#64; rw [BitVec.add_assoc]; rfl)
    have keeps := copied_keeps_shared c opened startup _ c.stackTable
    have same := read_limbs_on c.table.valid keeps 272 (by change 272 + 32 ≤ 304; decide)
    change (readLimbs ready.mem (ready.readReg64 .x27)).value = _
    rw [baseB, same]
    exact c.coefficientWord
  obtain ⟨calculated, arithmeticEvents, sequence, arithmeticPath, copyPC, resources, result, arithmeticCount⟩ :=
    execute_arithmetic ready first second arithmeticPC work firstX firstY firstZ secondX secondY secondZ b
  have afterArithmetic := readyPath.append arithmeticPath
  have unchanged := call_sequence_frame sequence
  have mathStack : calculated.sp = (stackBuffer s).base := unchanged.1.trans (copied.stack.trans opened.stack)
  have mathOutput : calculated.readReg64 .x19 = (outputBuffer s).base :=
    unchanged.2.1.trans (copied.output.trans opened.output)
  have outFrame := output_frame_from_invocation c afterArithmetic mathStack mathOutput
  let written := runDecoded copyResult calculated
  obtain ⟨outputEvents, outputPath, outputCount, storeTrace⟩ := output_replay calculated outFrame copyPC (resources.loaded .parent) resources.active
  have beforeReturn := afterArithmetic.append outputPath
  have stores := output_copy calculated outFrame
  have returnPC : written.pc = base + 1120#64 := by
    change written.pc = _
    rw [stores.2.1, copyPC, BitVec.add_assoc]
    rfl
  have outputSp : written.sp = (stackBuffer s).base := stores.2.2.2.2.trans mathStack
  have alignment : ((written.sp + 448#64) &&& 15#64 == 0#64) = true := by
    have saved : written.sp + 448#64 = s.sp - 96#64 := by rw [outputSp]; change s.sp - 544#64 + 448#64 = _; bv_omega
    rw [saved, c.saveAligned]
    rfl
  obtain ⟨returnEvents, returnPath, closed, returnCount, returnTrace⟩ := close_frame written returnPC
    (outputPath.keeps_code (resources.loaded .parent)) (stores.2.2.1.trans resources.active)
    alignment (reads_saved c beforeReturn outputSp)
  have readyStack : ready.sp = s.sp - 544#64 := copied.stack.trans opened.stack
  have workspaceShape : workspace ready = regionSlice (stackBuffer s) 0 448 := by
    simp [workspace, regionSlice, readyStack, stackBuffer]
  have workspaceValid : (workspace ready).Valid := by
    rw [workspaceShape]
    exact regionSlice_valid _ _ _ c.stackRead.valid (by change 0 + 448 ≤ 544; decide)
  have preserveSaved (addr : BitVec 64) (hit : (saveArea s).Contains addr) :
      written.mem.cells addr = (frameMem s 96#64).cells addr := by
    have stackHit : (stackBuffer s).Contains addr :=
      regionSlice_inside _ _ _ c.stackRead.valid (by change 448 + 96 ≤ 544; decide) addr hit
    have outputApart (i : Fin 3) : ¬(toCoordinate calculated i).Contains addr := by
      rw [output_at_entry mathOutput]
      intro pointHit
      exact c.stackOutput addr ⟨stackHit, regionSlice_inside _ _ _ c.output.valid (output_fits i) addr pointHit⟩
    have workApart : ¬(workspace ready).Contains addr := by
      rw [workspaceShape]
      intro workHit
      exact regionSlices_disjoint _ 0 448 448 96 c.stackRead.valid (by decide) (by change 448 + 96 ≤ 544; decide)
        addr ⟨workHit, hit⟩
    have inputApart (i : Fin 6) : ¬(initialLocal initial i).Contains addr := by
      rw [local_at_entry opened]
      intro localHit
      exact regionSlices_disjoint _ (32 * i.val) 32 448 96 c.stackRead.valid
        (input_fits_stack i) (by change 448 + 96 ≤ 544; decide) addr ⟨localHit, hit⟩
    exact (output_keeps_outside calculated outFrame addr outputApart).trans
      ((call_sequence_outside sequence workspaceValid addr workApart).trans
        ((input_keeps_outside initial initialFrame addr inputApart).trans (congrArg (fun m => m.cells addr) opened.memory)))
  have registers := restores_saved c outputSp preserveSaved
  have resultWords (i : Fin 3) := congrArg Words.value (stores.1 i)
  have finalOutput : readPoint (closeFrame written) (outputBuffer s).base = residues (reference first second) := by
    have writesTo : written.readReg64 .x19 = (outputBuffer s).base := stores.2.2.2.1.trans mathOutput
    have representation : readPoint (closeFrame written) (outputBuffer s).base = readResult written := by
      simp [readPoint, readResult, toCoordinate, writesTo, closed.memory]
    rw [representation]
    unfold readResult
    rw [resultWords 0, resultWords 1, resultWords 2]
    exact result
  refine ⟨closeFrame written, _, beforeReturn.append returnPath, ⟨finalOutput, ?_, ?_, ?_, closed.status,
      (result_status calculated).trans (returned_zero sequence (by decide)), ?_⟩, ?_, ?_⟩
  · rw [closed.stack, outputSp]
    change s.sp - 544#64 + 544#64 = _
    bv_omega
  · rw [closed.pc, show written.sp + 456#64 = written.sp + 448#64 + BitVec.ofNat 64 (8 * 1) by
      rw [BitVec.add_assoc]; rfl]
    exact registers 1
  · intro i
    exact (closed.registers i).trans (registers i)
  · intro addr outsideStack outsideOutput
    have outApart (i : Fin 3) : ¬(toCoordinate calculated i).Contains addr := by
      rw [output_at_entry mathOutput]
      exact fun hit => outsideOutput (regionSlice_inside _ _ _ c.output.valid (output_fits i) addr hit)
    have localApart (i : Fin 6) : ¬(initialLocal initial i).Contains addr := by
      rw [local_at_entry opened]
      exact fun hit => outsideStack (regionSlice_inside _ _ _ c.stackRead.valid (by change _ ≤ 544; omega) addr hit)
    have workApart : ¬(workspace ready).Contains addr := by
      rw [workspaceShape]
      exact fun hit => outsideStack (regionSlice_inside _ _ _ c.stackRead.valid (by change 0 + 448 ≤ 544; decide) addr hit)
    have savedValid : (saveArea s).Valid := regionSlice_valid _ _ _ c.stackRead.valid (by change 448 + 96 ≤ 544; decide)
    have saveApart : ¬(saveArea s).Contains addr := fun hit =>
      outsideStack (regionSlice_inside _ _ _ c.stackRead.valid (by change 448 + 96 ≤ 544; decide) addr hit)
    have distance := caller_outside_delta _ savedValid addr saveApart
    change 96 ≤ (addr - ((stackBuffer s).base + 448#64)).toNat at distance
    have savedBase : (stackBuffer s).base + 448#64 = s.sp - 96#64 := by
      change s.sp - 544#64 + 448#64 = _
      bv_omega
    rw [savedBase] at distance
    rw [closed.memory, output_keeps_outside calculated outFrame addr outApart,
      call_sequence_outside sequence workspaceValid addr workApart, input_keeps_outside initial initialFrame addr localApart,
      opened.memory, frameMem]
    exact writeWords_outside _ _ _ 12 addr distance
  · simp only [List.length_append, prologueCount, inputCount, outputCount, returnCount]
    omega
  · refine ⟨calculated, arithmeticEvents, ⟨opened, copied, work, sequence, outFrame, copyPC,
      stores.2.2.1.trans resources.active⟩, ?_⟩
    have savedLink : written.mem.read64 (written.sp + 448#64 + 8#64) = s.readReg64 .lr := registers 1
    have tail : returnEvents = exitEvents (base + 1120#64) (s.sp - 544#64) (s.readReg64 .lr) := by
      rw [returnTrace, closing_trace written alignment (reads_saved c beforeReturn outputSp),
        savedLink, returnPC, outputSp]
      rfl
    rw [startTrace, copyTrace, storeTrace, tail]

end Crypto.P256.PointAdd.ARM64
