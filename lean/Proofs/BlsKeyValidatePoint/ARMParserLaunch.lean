import Proofs.BlsKeyValidatePoint.ARMParserAdmission
import Proofs.BlsKeyValidatePoint.ARMTrace

set_option maxRecDepth 16000
set_option maxHeartbeats 4500000

namespace Crypto.BlsKeyValidatePoint.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (call_state)
open Crypto.HMACSHA256 (regionSlice_valid)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_outside)
open Crypto.BlsG1Uncompress.ARM64 (words_of_same_cells inputBytes)

def launchParser (s : State) : State := execute parserCall (runDecoded capture s)

def parserPrefix (base sp : Address) :=
  captureEvents base sp ++ [show InstructionObservation from ⟨base + 44#64, parserBase base, sp - 256#64, sp - 256#64, []⟩]

structure ParserStarted {base : Address} (s : State) (c : ParserInvocation (parserBase base)) : Prop where
  cpu : c.cpu = launchParser s
  path : LinkedExecution (imageAt base) s (parserPrefix base s.sp) c.cpu
  stack : c.cpu.sp = s.sp - 256#64
  output : c.cpu.readReg64 .x20 = s.readReg64 .x1
  source : c.cpu.readReg64 .x0 = s.readReg64 .x0
  result : c.cpu.readReg64 .x1 = c.cpu.sp
  link : c.cpu.readReg64 .lr = base + 48#64
  encoding : inputBytes c.cpu = inputBytes s
  memory : c.cpu.mem = frameMem s 96#64
  frame : ∀ p, ¬ (savedSlot s).Contains p → c.cpu.mem.cells p = s.mem.cells p

private theorem parser_call_frame (s : State) :
    let t := execute parserCall s
    t.sp = s.sp ∧ t.readReg64 .x20 = s.readReg64 .x20 ∧
      t.readReg64 .x0 = s.readReg64 .x0 ∧ t.readReg64 .x1 = s.readReg64 .x1 ∧
      t.mem = s.mem ∧ t.status = s.status := by
  rw [parserCall, call_state]
  simp (config := {decide := true}) [State.writeReg64, State.readReg64, Arm64.RegFile.read,
    Arm64.RegFile.write, State.setPC]

theorem launch_parser {base : Address} {s : State}
    (resources : ParserResources base s) (pc : s.pc = base) (live : s.status = .Running)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem) :
    ∃ c : ParserInvocation (parserBase base), ParserStarted s c := by
  have valid := stack_valid resources.stackAvailable
  have savedValid : (savedSlot s).Valid :=
    regionSlice_valid _ _ _ valid (by change 2544 + 96 ≤ 2640; decide)
  have alignment := BlsG1Double.ARM64.aligned_sub _ 96#64 (beq_iff_eq.mp resources.alignedStack)
    (by decide)
  have writable (i : Fin 12) :
      s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    have grant := caller_region_write s.mem (savedSlot s) savedValid
      (Crypto.HMACSHA256.writeGrant_slice _ _ _ _ valid (by change 2544 + 96 ≤ 2640; decide) resources.stackWrite)
      (8 * i.val) 8 (by have bounded := i.isLt; change 8 * i.val + 8 ≤ 96; omega)
    rwa [saved_address] at grant
  let captured := runDecoded capture s
  have cap := capture_effect s resources.alignedStack alignment writable
  have capturedPath := capture_path pc loaded live resources.alignedStack alignment writable
  have atCall : captured.pc = base + 44#64 := cap.pc.trans (congrArg (· + 44#64) pc)
  obtain ⟨call, entry, link⟩ := parser_call_step atCall (cap.live.trans live) (capturedPath.keeps_code loaded)
  obtain ⟨callSP, callOutput, callSource, callScratch, callMem, callLive⟩ := parser_call_frame captured
  have placed : (launchParser s).sp = s.sp - 256#64 := callSP.trans cap.stack
  have output : (launchParser s).readReg64 .x20 = s.readReg64 .x1 := callOutput.trans cap.output
  have source : (launchParser s).readReg64 .x0 = s.readReg64 .x0 := callSource.trans cap.source
  have result : (launchParser s).readReg64 .x1 = (launchParser s).sp :=
    callScratch.trans (cap.localPoint.trans callSP.symm)
  have memory : (launchParser s).mem = frameMem s 96#64 := callMem.trans cap.memory
  have alive : (launchParser s).status = .Running := callLive.trans (cap.live.trans live)
  have path : LinkedExecution (imageAt base) s (parserPrefix base s.sp) (launchParser s) := by
    unfold parserPrefix
    rw [show s.sp - 256#64 = captured.sp from cap.stack.symm]
    exact capturedPath.append call
  have frame p (away : ¬ (savedSlot s).Contains p) :
      (launchParser s).mem.cells p = s.mem.cells p := by
    have unrelated := caller_outside_delta _ savedValid p away
    rw [saved_address] at unrelated
    rw [memory]
    exact writeWords_outside _ _ _ 12 p unrelated
  let inv := parser_invocation resources path entry link placed alive result source frame
  have equivalence : inputBytes (launchParser s) = inputBytes s := by
    have inputSame : parserInput (launchParser s) = parserInput s := by
      simp [parserInput, BlsG1Uncompress.ARM64.input, source]
    unfold inputBytes
    change (BlsFpNeg.ARM64.readWords (launchParser s).mem (parserInput (launchParser s)).base).bytes = _
    rw [inputSame]
    congr 1
    apply words_of_same_cells (parserInput s) resources.inputValid (by change 48 ≤ 48; decide)
    intro p here
    apply frame p
    intro saved
    exact resources.stackInput p ⟨Crypto.HMACSHA256.regionSlice_inside _ _ _ valid
      (by change 2544 + 96 ≤ 2640; decide) p saved, here⟩
  exact ⟨inv, rfl, path, placed, output, source, result, link, equivalence, memory, frame⟩

end Crypto.BlsKeyValidatePoint.ARM64
