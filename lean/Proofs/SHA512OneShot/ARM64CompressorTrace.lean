import Proofs.SHA512OneShot.ARM64BlockLoopTrace
import Proofs.SHA512Block.ARM64CompressionRegisters

namespace Crypto.SHA512OneShot.ARM64

open Crypto.ARM64.Imported (runDecoded InstructionObservation instructionObservation dataAccesses
  addWithCarry64_sub addWithCarry64_add)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine checkStraightLine_permitted fragment_replay)
open Crypto.AES128CTR.ARM64 (nativeSaved decoded_register_frame)
open Crypto.SHA512Block.ARM64
open Crypto.Reference.SHA512Block (Word Block)

def prepared (s : Arm64.State) := runDecoded blockGate s
def blockEpilogue := blockReturn.drop 2
def compressorEnd (n : Nat) (s : Arm64.State) := runBlocks n (prepared s)
def runCompressor (n : Nat) (s : Arm64.State) := runDecoded blockEpilogue (compressorEnd n s)

private def gateEvents (pc sp count : Word) : List InstructionObservation :=
  let new := sp - 640#64
  [⟨pc, pc + 4#64, sp, new, []⟩,
    ⟨pc + 4#64, pc + (if count = 0#64 then 916#64 else 8#64), new, new, []⟩]

private theorem gate_observed (s : Arm64.State) :
    decodedEvents blockGate s = gateEvents s.pc s.sp (s.readReg64 .x2) := by
  have sub := addWithCarry64_sub s.sp 640#64
  rw [show (~~~640#64) = 18446744073709550975#64 by rfl] at sub
  by_cases empty : s.regs.regs 2#5 = 0#64 <;>
    simp (config := {decide := true}) [blockGate, blockEntry, gateEvents, decodedEvents,
      instructionObservation, dataAccesses, Arm64.execInstWithSvc, Arm64.execAddSubImm,
      Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.advancePC,
      Arm64.State.setPC, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.RegFile.read, sub, empty, BitVec.add_assoc]

private def epilogueEvents (pc sp lr : Word) : List InstructionObservation :=
  [⟨pc, pc + 4#64, sp, sp + 640#64, []⟩, ⟨pc + 4#64, lr, sp + 640#64, sp + 640#64, []⟩]

private theorem epilogue_observed (s : Arm64.State) :
    decodedEvents blockEpilogue s = epilogueEvents s.pc s.sp (s.readReg64 .lr) := by
  simp (config := {decide := true}) [blockEpilogue, blockReturn, epilogueEvents, decodedEvents,
    instructionObservation, dataAccesses, Arm64.execInstWithSvc, Arm64.execAddSubImm,
    Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.advancePC,
    Arm64.State.setPC, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.RegFile.read, addWithCarry64_add]

private theorem epilogue_status (s : Arm64.State) : (runDecoded blockEpilogue s).status = s.status := by
  rfl

private theorem prepared_register (s : Arm64.State) (r : BitVec 5) :
    (prepared s).regs.regs r = s.regs.regs r := by rw [prepared, (blockGate_effect s).registers]

private theorem runBlocks_link (n : Nat) (s : Arm64.State) :
    (runBlocks n s).readReg64 .lr = s.readReg64 .lr := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    change (runBlocks n (runBlock s)).readReg64 .lr = _
    rw [ih]
    have head := decoded_register_frame nativeSaved blockSetup s (by decide +kernel)
    have body := compressor_keeps (runDecoded blockSetup s)
    have tail := decoded_register_frame nativeSaved blockLatch (compressorDigest (runDecoded blockSetup s))
      (by decide +kernel)
    exact ((head.trans body).trans tail).regs 30 (by decide)

set_option maxRecDepth 8192 in
theorem runCompressor_tracePublic {base : Word} {s t : Arm64.State} (left right : List Block)
    (lengths : left.length = right.length) (fit : left.length < 2 ^ 64)
    (a : LoopInputs left (prepared s)) (b : LoopInputs right (prepared t))
    (pcS : s.pc = base) (pcT : t.pc = base)
    (textS : (blockProgram base).CodeLoaded s.mem) (textT : (blockProgram base).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (same : BlockPublic s t) (returnPC : s.readReg64 .lr = t.readReg64 .lr)
    (countS : s.readReg64 .x2 = BitVec.ofNat 64 left.length)
    (countT : t.readReg64 .x2 = BitVec.ofNat 64 right.length) :
    ∃ code events,
      Replay (blockProgram base) s code events (runCompressor left.length s) ∧
      Replay (blockProgram base) t code events (runCompressor right.length t) ∧
      code.all Crypto.Poly1305.ARM64.localInstruction = true ∧ events.length ≤ 16000 * left.length + 4 := by
  have gateCheck : checkStraightLine blockProgram 0 blockGate = true := by decide +kernel
  have returnCheck : checkStraightLine blockProgram 916 blockEpilogue = true := by decide +kernel
  have frontS := blockGate_effect s
  have frontT := blockGate_effect t
  obtain ⟨_, beginS⟩ := fragment_replay gateCheck (by simpa using pcS) textS (frontS.status.trans liveS)
  obtain ⟨_, beginT⟩ := fragment_replay gateCheck (by simpa using pcT) textT (frontT.status.trans liveT)
  have countSame : s.readReg64 .x2 = t.readReg64 .x2 := by rw [countS, countT, lengths]
  have beginMatch : decodedEvents blockGate s = decodedEvents blockGate t := by
    rw [gate_observed, gate_observed, same.pc, same.stack, countSame]
  have atInput (u : Arm64.State) : (prepared u).readReg64 .x1 = u.readReg64 .x1 := prepared_register u 1
  have atHash (u : Arm64.State) : hashAddress (prepared u) = hashAddress u := prepared_register u 0
  have atCount (u : Arm64.State) : (prepared u).readReg64 .x2 = u.readReg64 .x2 := prepared_register u 2
  have arguments : BlockPublic (prepared s) (prepared t) := by
    refine ⟨?_, frontS.stack.trans ((congrArg (· - 640#64) same.stack).trans frontT.stack.symm), ?_, ?_⟩
    · rw [show (prepared s).pc = _ from frontS.cursor, show (prepared t).pc = _ from frontT.cursor, same.pc, countSame]
    · rw [atInput, atInput, same.source]
    · rw [atHash, atHash, same.hash]
  have nonzero : left ≠ [] → s.readReg64 .x2 ≠ 0#64 := by
    intro nonempty zero
    rw [countS] at zero
    have value := congrArg BitVec.toNat zero
    change left.length % 2^64 = 0 at value
    rw [Nat.mod_eq_of_lt fit] at value
    exact nonempty (List.length_eq_zero_iff.mp value)
  have entersS (h : left ≠ []) : (prepared s).pc = base + 8#64 := by
    rw [show (prepared s).pc = _ from frontS.cursor, pcS, if_neg (nonzero h)]
  have entersT (h : right ≠ []) : (prepared t).pc = base + 8#64 := by
    rw [← arguments.pc]
    apply entersS
    intro empty
    apply h
    apply List.length_eq_zero_iff.mp
    simpa [empty] using lengths.symm
  obtain ⟨_, _, middleS, middleT, after, returnSite, finalTextS, finalTextT, forms, bound, _⟩ :=
    runBlocks_tracePublic left right lengths fit a b entersS entersT
      (beginS.keeps_code (checkStraightLine_permitted gateCheck) textS)
      (beginT.keeps_code (checkStraightLine_permitted gateCheck) textT)
      beginS.done_running beginT.done_running arguments ((atCount s).trans countS) ((atCount t).trans countT)
  have exitS : (compressorEnd left.length s).pc = base + 916#64 := by
    by_cases empty : left = []
    · subst left
      have zero : s.readReg64 .x2 = 0#64 := countS
      change (prepared s).pc = _
      rw [show (prepared s).pc = _ from frontS.cursor, pcS, if_pos zero]
    · exact returnSite empty
  have exitT : (compressorEnd right.length t).pc = base + 916#64 := after.pc.symm.trans exitS
  have exitLink (u : Arm64.State) (n : Nat) : (compressorEnd n u).readReg64 .lr = u.readReg64 .lr :=
    (runBlocks_link n (prepared u)).trans (prepared_register u 30)
  have endMatch : decodedEvents blockEpilogue (compressorEnd left.length s) =
      decodedEvents blockEpilogue (compressorEnd right.length t) := by
    rw [epilogue_observed, epilogue_observed, exitS, exitT,
      show (compressorEnd left.length s).sp = (compressorEnd right.length t).sp from after.stack,
      exitLink, exitLink, returnPC]
  obtain ⟨_, endS⟩ := fragment_replay returnCheck exitS finalTextS ((epilogue_status _).trans middleS.done_running)
  obtain ⟨_, endT⟩ := fragment_replay returnCheck exitT finalTextT ((epilogue_status _).trans middleT.done_running)
  rw [beginS.decoded_events] at beginS
  rw [beginT.decoded_events, ← beginMatch] at beginT
  rw [endS.decoded_events] at endS
  rw [endT.decoded_events, ← endMatch] at endT
  refine ⟨_, _, (beginS.append middleS).append endS, (beginT.append middleT).append endT, ?_, ?_⟩
  · have beginForms : blockGate.all Crypto.Poly1305.ARM64.localInstruction = true := by decide +kernel
    have endForms : blockEpilogue.all Crypto.Poly1305.ARM64.localInstruction = true := by decide +kernel
    simp [List.all_append, beginForms, forms, endForms]
  · rw [List.length_append, List.length_append, beginS.event_count, endS.event_count]
    have short : blockGate.length + blockEpilogue.length = 4 := by decide +kernel
    omega

end Crypto.SHA512OneShot.ARM64
