import Proofs.Keccak256.ARM64Public

namespace Crypto.Keccak256.ARM64

open Crypto.ARM64.Imported
open EthLib.Cryptography.Hash.Keccak (RATE_256)

structure SamePublicCall (s t : Arm64.State) (m n : Crypto.Reference.ByteList) : Prop where
  stack : s.sp = t.sp
  input : s.readReg64 .x0 = t.readReg64 .x0
  output : s.readReg64 .x1 = t.readReg64 .x1
  link : s.readReg64 .lr = t.readReg64 .lr
  offset : m.offset = n.offset
  count : m.bytes.size = n.bytes.size

def headerCode : List Arm64.Instr := prologue.take 3

def unpacked (s : Arm64.State) : Arm64.State :=
  ((s.writeReg64 .sp (frameBase s)).writeReg64 .x2 (s.mem.read64 (s.readReg64 .x0 + 8#64))).writeReg64
    .x3 (s.mem.read64 (s.readReg64 .x0 + 16#64)) |>.setPC (s.pc + 12#64)

private theorem run_append (a b : List Arm64.Instr) (s : Arm64.State) :
    runRoundCode (a ++ b) s = runRoundCode b (runRoundCode a s) := by
  simp only [runRoundCode, List.foldl_append]

private theorem trace_append (a b : List Arm64.Instr) (s : Arm64.State) :
    trace (a ++ b) s = trace a s ++ trace b (runRoundCode a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons i rest ih => simp only [trace, List.cons_append, ih]; rfl

private theorem subtract_frame (s : Address) :
    (Arm64.AddWithCarry64 s 0xfffffffffffffe6f#64 true).1 = s - 400#64 := addWithCarry64_sub s 400#64

private theorem header_run {base : Address} {s : Arm64.State} {message : Crypto.Reference.ByteList}
    (entry : CallEntry base s message) :
    runRoundCode headerCode s = unpacked s := by
  have canOffset := entry.headerOffset
  have canCount := entry.headerCount
  change s.mem.canRead (s.readReg64 (.gpr 0#5) + 8#64) 8 = true at canOffset
  change s.mem.canRead (s.readReg64 (.gpr 0#5) + 16#64) 8 = true at canCount
  simp (config := { decide := true }) [runRoundCode, headerCode, prologue, unpacked, frameBase,
    Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.execLdr, Arm64.checkAddrSPAligned,
    Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.Memory.readSized,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.Reg.x0, Arm64.Reg.x2, Arm64.Reg.x3,
    Arm64.State.writeReg64, Arm64.RegFile.read, Arm64.RegFile.write, Arm64.State.readReg64,
    Arm64.State.setPC, Arm64.State.advancePC, subtract_frame, BitVec.add_assoc] at canOffset canCount ⊢
  simp only [show (0#5 : BitVec 5) ≠ 2#5 by decide, if_false, canOffset, canCount, Bool.true_eq_false]
  rw [BitVec.add_assoc]
  rfl

private theorem header_public {base : Address} {s t : Arm64.State} {m n : Crypto.Reference.ByteList}
    (left : CallEntry base s m) (right : CallEntry base t n) (same : SamePublicCall s t m n) :
    trace headerCode s = trace headerCode t ∧
    PublicAt 12 (runRoundCode headerCode s) (runRoundCode headerCode t) ∧
    (runRoundCode headerCode s).pc = base + 12#64 := by
  have pc : s.pc = t.pc := left.pc.trans right.pc.symm
  have offValues : s.mem.read64 (s.readReg64 .x0 + 8#64) = t.mem.read64 (t.readReg64 .x0 + 8#64) := by
    rw [left.input.offset, right.input.offset, same.offset]
  have countValues : s.mem.read64 (s.readReg64 .x0 + 16#64) = t.mem.read64 (t.readReg64 .x0 + 16#64) := by
    rw [left.input.count, right.input.count, same.count]
  refine ⟨?_, ?_, ?_⟩
  · have sOff := left.headerOffset
    have sCount := left.headerCount
    have tOff := right.headerOffset
    have tCount := right.headerCount
    change s.mem.canRead (s.readReg64 (.gpr 0#5) + 8#64) 8 = true at sOff
    change s.mem.canRead (s.readReg64 (.gpr 0#5) + 16#64) 8 = true at sCount
    change t.mem.canRead (t.readReg64 (.gpr 0#5) + 8#64) 8 = true at tOff
    change t.mem.canRead (t.readReg64 (.gpr 0#5) + 16#64) 8 = true at tCount
    have source : s.readReg64 (.gpr 0#5) = t.readReg64 (.gpr 0#5) := same.input
    simp (config := { decide := true }) [trace, headerCode, prologue, instructionObservation, dataAccesses,
      Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.execLdr, Arm64.checkAddrSPAligned,
      Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.Memory.readSized,
      Arm64.State.readReg, Arm64.State.writeReg, Arm64.Reg.x0, Arm64.Reg.x2, Arm64.Reg.x3,
      Arm64.State.writeReg64, Arm64.RegFile.read, Arm64.RegFile.write, Arm64.State.readReg64,
      Arm64.State.setPC, Arm64.State.advancePC, subtract_frame, BitVec.add_assoc]
      at sOff sCount tOff tCount source ⊢
    rw [source] at sOff sCount
    simp only [show (0#5 : BitVec 5) ≠ 2#5 by decide, if_false, pc, same.stack, source, sOff, sCount,
      tOff, tCount, Bool.true_eq_false, true_and, and_true]
  · rw [header_run left, header_run right]
    refine ⟨by simp [unpacked, pc], by simp [unpacked, frameBase, same.stack], ?_, ?_⟩
    · intro r visible
      have possibilities : r.toNat = 0 ∨ r.toNat = 1 ∨ r.toNat = 2 ∨ r.toNat = 3 ∨ r.toNat = 30 := by
        simpa [publicGPR, or_assoc, or_left_comm, or_comm] using visible
      have registers : r = 0#5 ∨ r = 1#5 ∨ r = 2#5 ∨ r = 3#5 ∨ r = 30#5 := by
        simpa only [← BitVec.toNat_inj] using possibilities
      rcases registers with rfl | rfl | rfl | rfl | rfl <;>
        simp (config := { decide := true }) [unpacked, trace_read_write_reg64, Arm64.Reg.x2, Arm64.Reg.x3]
      all_goals first | exact same.input | exact same.output | exact offValues | exact countValues | exact same.link
    · intro denied
      cases (show publicFlags 12 = false by decide).symm.trans denied
  · rw [header_run left]
    change s.pc + 12#64 = _
    rw [left.pc]

private theorem AddressPath.drop_start {base : Address} {cpu : Arm64.State} {first rest : List Arm64.Instr}
    (path : AddressPath base cpu (first ++ rest)) : AddressPath base (runRoundCode first cpu) rest := by
  induction first generalizing cpu with
  | nil => exact path
  | cons instruction more ih =>
    cases path with
    | step _ _ _ _ tail => exact ih tail

def headTail (code : List Arm64.Instr) (m : ByteArray) : List Arm64.Instr :=
  prologue.drop 3 ++ zeroStateCode ++ fullBlocksCode code (m.size / RATE_256) ++ finalBlockCode code (m.size % RATE_256)

theorem head_body (code : List Arm64.Instr) (m : ByteArray) :
    bodyCode code m = headerCode ++ (headTail code m ++ returnCode.dropLast) := by
  simp only [bodyCode, initializeCode, headTail, List.append_assoc]
  have prologueParts : prologue = headerCode ++ prologue.drop 3 := by decide +kernel
  nth_rw 1 [prologueParts]
  simp only [List.append_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem call_public_trace {base : Address} {code : List Arm64.Instr} (identified : roundCode = some code)
    {s t : Arm64.State} {m n : Crypto.Reference.ByteList}
    (left : CallEntry base s m) (right : CallEntry base t n) (same : SamePublicCall s t m n)
    (sd : ∀ i : Fin 32, OutsideFrameWords (frameBase s) (s.readReg64 .x1 + BitVec.ofNat 64 i.val))
    (td : ∀ i : Fin 32, OutsideFrameWords (frameBase t) (t.readReg64 .x1 + BitVec.ofNat 64 i.val)) :
    trace (callCode code m.bytes) s = trace (callCode code n.bytes) t := by
  obtain ⟨_, _, _, sDone, _, _, path⟩ := decoded_call_matches identified s m left sd
  obtain ⟨_, _, _, tDone, _, _, _⟩ := decoded_call_matches identified t n right td
  have sameCode : callCode code n.bytes = callCode code m.bytes := by simp only [callCode, same.count]
  rw [sameCode] at tDone ⊢
  obtain ⟨traceHead, related, atRemaining⟩ := header_public left right same
  have shape : callCode code m.bytes = headerCode ++ ((headTail code m.bytes ++ returnCode.dropLast) ++ [.ret .lr]) := by
    rw [call_last, head_body, List.append_assoc]
  have noEarly := body_has_no_return identified m.bytes
  rw [head_body, List.all_append, Bool.and_eq_true] at noEarly
  simp only [shape, trace_append headerCode, traceHead]
  congr 1
  rw [shape, run_append] at sDone tDone
  exact trace_public_after_header related atRemaining (by decide) (by decide)
    ((shape ▸ path).drop_start) rfl noEarly.2 sDone tDone

end Crypto.Keccak256.ARM64
