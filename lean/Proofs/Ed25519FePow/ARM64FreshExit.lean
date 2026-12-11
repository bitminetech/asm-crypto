import Proofs.Ed25519FePow.ARM64LoopGrants
import Proofs.AES128CTR.ARM64CallReturn

namespace Crypto.Ed25519.FePow.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded caller_region_write caller_region_read caller_outside_delta caller_region_contains_offset)
open Crypto.AES128CTR.ARM64 (caller_restores decoded_register_frame)
open Crypto.X25519.Add.ARM64 (readWords storeWords)
open Crypto.HMACSHA256.ARM64 (frameMem read64_eq_of_cells savedRegister writeWords_word)

def copied (s : State) := runDecoded powerOutput s
def returned (s : State) := runDecoded powerRestore (copied s)

structure OutputAccess (s : State) : Prop where
  aligned : s.spAligned = true
  read : ∀ i : Fin 4, s.mem.canRead (s.sp + 32#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  write : ∀ i : Fin 4, s.mem.canWrite (s.readReg64 .x19 + BitVec.ofNat 64 (8 * i.val)) 8 = true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem copyOut_effect (s : State) (ready : OutputAccess s) :
    (copied s).mem = storeWords s.mem (s.readReg64 .x19) (readWords s.mem (s.sp + 32#64)) ∧
    (copied s).sp = s.sp ∧ (copied s).pc = s.pc + 20#64 ∧ (copied s).status = s.status ∧ (copied s).readReg64 .x0 = 0#64 := by
  have r0 := ready.read 0
  have r1 := ready.read 1
  have r2 := ready.read 2
  have r3 := ready.read 3
  have w0 := ready.write 0
  have w1 := ready.write 1
  have w2 := ready.write 2
  have w3 := ready.write 3
  have aligned := ready.aligned
  unfold State.spAligned at aligned
  simp (config := {decide := true}) [State.readReg64, RegFile.read, BitVec.add_assoc] at r0 r1 r2 r3 w0 w1 w2 w3
  simp (config := {decide := true}) [copied, powerOutput, runDecoded, readWords, storeWords,
    execInstWithSvc, execMoveWide, execLdp, execStp, evalAddrMode, State.spAligned,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, State.readReg64,
    State.writeReg, State.writeReg64, State.readReg, State.advancePC, State.setMem,
    RegFile.read, RegFile.write, Memory.readSized, Memory.writeSized,
    aligned, r0, r1, r2, r3, w0, w1, w2, w3, BitVec.add_assoc]

private theorem saved_word (s : State) (resultMem : Memory)
    (savedCells : ∀ j : Fin 96, let p := s.sp - 96#64 + BitVec.ofNat 64 j.val
      resultMem.cells p = (frameMem s 96#64).cells p)
    (i : Fin 12) : resultMem.read64 (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) =
      s.readReg64 (savedRegister i.val) := by
  let savedMem := frameMem s 96#64
  let position := s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)
  have cells (j : Fin 8) : resultMem.cells (position + BitVec.ofNat 64 j.val) =
      savedMem.cells (position + BitVec.ofNat 64 j.val) := by
    have address : position + BitVec.ofNat 64 j.val = s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val + j.val) := by
      unfold position
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (congrArg resultMem.cells address).trans
      ((savedCells ⟨8 * i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩).trans
        (congrArg savedMem.cells address.symm))
  have same : resultMem.read64 position = savedMem.read64 position := read64_eq_of_cells _ cells
  have slot : savedMem.read64 position = s.readReg64 (savedRegister i.val) :=
    writeWords_word _ _ _ 12 i.val i.isLt (by decide)
  exact same.trans slot


def instructionBound : Nat := 18 + 319 * 255 + 5 + 8

structure SerialResult {base : Word} (c : Call base) (state : State) : Prop where
  bounded : BoundedPath base c.cpu state instructionBound
  pc : state.pc = c.cpu.readReg64 .lr
  sp : state.sp = c.cpu.sp
  running : state.status = .Running
  success : state.readReg64 .x0 = 0#64
  saved : ∀ i : Fin 12, state.readReg64 (savedRegister i.val) =
    c.cpu.readReg64 (savedRegister i.val)
  exact : fieldAt state (outputArea c.cpu).base =
    foldedReference (fieldAt c.cpu (inputArea c.cpu).base) (exponent c.cpu)
  residues : RepresentsPower (fieldAt c.cpu (inputArea c.cpu).base) (exponent c.cpu)
    (fieldAt state (outputArea c.cpu).base)
  outside : ∀ p, ¬(stackArea c.cpu).Contains p → ¬(outputArea c.cpu).Contains p →
    state.mem.cells p = c.cpu.mem.cells p

theorem SerialResult.path {base : Word} {c : Call base} {state : State} (result : SerialResult c state) :
    Path base c.cpu state := result.bounded.path

attribute [local irreducible] iterate runDecoded

theorem output_access {base : Word} {c : Call base} {last : State} (body : BodyRun c last) :
    OutputAccess last := by
  refine ⟨body.stack.aligned, (fun i => by simpa only [Nat.mul_comm] using (body.stack.mulGrants true).left i), ?_⟩
  intro i
  rw [body.target]
  apply body.path.writable
  apply caller_region_write _ _ c.outputValid c.outputWrite _ _
  have bound := i.isLt
  change 8 * i.val + 8 ≤ 32
  omega

structure ExitReady {base : Word} (c : Call base) (last : State) : Prop where
  copy : BoundedPath base last (copied last) 5
  site : (copied last).pc = base + 168#64
  frame : (copied last).sp = (c.cpu.sp - 96#64) - 96#64
  aligned : (c.cpu.sp - 96#64) &&& 15#64 = 0#64
  readable : ∀ i : Fin 12, (copied last).mem.canRead
    (c.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  values : ∀ i : Fin 12, (copied last).mem.read64
    (c.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) = c.cpu.readReg64 (savedRegister i.val)
  memory : (copied last).mem = storeWords last.mem (outputArea c.cpu).base
    (readWords last.mem (last.sp + 32#64))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem exit_ready {base : Word} {c : Call base} {last : State}
    (body : BodyRun c last) : ExitReady c last := by
  let out := copied last
  have access := output_access body
  have effect := copyOut_effect last access
  have live : out.status = .Running := effect.2.2.2.1.trans body.path.running
  have copySite : out.pc = base + 168#64 := by
    change (copied last).pc = _
    rw [effect.2.2.1, body.instruction, BitVec.add_assoc]
    rfl
  obtain ⟨events, native⟩ := Crypto.Poly1305.ARM64.fragment_replay
    power_decodes.2.2.2.2.2.2.2.2.2.2.1 body.instruction
    (body.path.code c.wrapper) live
  have copyPath : BoundedPath base last out 5 :=
    replay_bounded (routine := .wrapper) native (by decide +kernel)
  have throughCopy := body.bounded.trans copyPath
  have regularSP : out.sp = (c.cpu.sp - 96#64) - 96#64 := by
    have h := effect.2.1.trans body.stack.position
    change out.sp = c.cpu.sp - 192#64 at h
    rw [h]
    bv_omega
  have frameAligned : (c.cpu.sp - 96#64) &&& 15#64 = 0#64 := by
    have fits : 256 ≤ c.cpu.sp.toNat := c.stackFits
    exact Crypto.Ed25519.PublicKey.ARM64.subAligned _ 96 (by omega) (by decide)
      (beq_iff_eq.mp c.stackAligned)
  have framePosition : (c.cpu.sp - 96#64) = (stackArea c.cpu).base + 160#64 := by
    change c.cpu.sp - 96#64 = c.cpu.sp - 256#64 + 160#64
    bv_omega
  have wordsRead (i : Fin 12) :
      out.mem.canRead (c.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [framePosition, BitVec.add_assoc, ← BitVec.ofNat_add]
    apply throughCopy.path.readable
    apply caller_region_read _ _ c.stack_valid c.stackRead
    have bound := i.isLt
    change 160 + 8 * i.val + 8 ≤ 256
    omega
  have outputMem : out.mem = storeWords last.mem (outputArea c.cpu).base (readWords last.mem (last.sp + 32#64)) := by
    rw [show out.mem = _ from effect.1, body.target]
  have cells (j : Fin 96) :
      let p := c.cpu.sp - 96#64 + BitVec.ofNat 64 j.val
      out.mem.cells p = (frameMem c.cpu 96#64).cells p := by
    let p := c.cpu.sp - 96#64 + BitVec.ofNat 64 j.val
    have inside : (stackArea c.cpu).Contains p := by
      unfold p
      rw [framePosition, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ c.stack_valid _ (by
        have bound := j.isLt
        change 160 + j.val < 256
        omega)
    have outside := caller_outside_delta _ c.outputValid p (fun hit => c.stackOutput p ⟨inside, hit⟩)
    change out.mem.cells p = _
    rw [outputMem, storeWords_outside _ _ _ _ outside]
    exact body.frame j
  have values := saved_word c.cpu out.mem cells
  exact ⟨copyPath, copySite, regularSP, frameAligned, wordsRead, values, outputMem⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
private theorem exit_from {base : Word} (c : Call base) (last : State)
    (body : BodyRun c last) : SerialResult c (returned last) := by
  let out := copied last
  have ready := exit_ready body
  have outputMem := ready.memory
  have effect := copyOut_effect last (output_access body)
  have throughCopy := body.bounded.trans ready.copy
  have live := throughCopy.path.running
  have abi := caller_restores c.cpu out 96#12 ready.aligned ready.readable ready.values ready.frame (live.trans c.running.symm)
  have returnedLive : (returned last).status = .Running := abi.2.2.1.trans c.running
  obtain ⟨returnEvents, epilogue⟩ := Crypto.Poly1305.ARM64.fragment_replay
    power_decodes.2.2.2.2.2.2.2.2.2.2.2 ready.site (throughCopy.path.code c.wrapper) returnedLive
  have restore : BoundedPath base out (returned last) 8 :=
    replay_bounded (routine := .wrapper) epilogue (by decide +kernel)
  have keepStatus := (decoded_register_frame (· == 0) powerRestore out (by decide +kernel)).regs 0 (by decide)
  have restoreMem : (returned last).mem = out.mem := abi.2.2.2.1
  have answer : fieldAt (returned last) (outputArea c.cpu).base = accumulator last := by
    change (readWords (returned last).mem (outputArea c.cpu).base).bytes =
      (readWords last.mem (last.sp + 32#64)).bytes
    rw [restoreMem, outputMem, readStoredWords]
  refine {
    bounded := throughCopy.trans restore
    pc := ?_
    sp := ?_
    running := returnedLive
    success := ?_
    saved := ?_
    exact := ?_
    residues := ?_
    outside := ?_
  }
  · exact abi.1
  · exact abi.2.1
  · change (runDecoded powerRestore out).readReg64 .x0 = 0#64
    exact keepStatus.trans effect.2.2.2.2
  · exact abi.2.2.2.2
  · exact answer.trans body.exactAccumulator
  · rw [answer]
    exact body.result
  · intro p noStack noOutput
    have apart := caller_outside_delta _ c.outputValid p noOutput
    change (returned last).mem.cells p = _
    rw [restoreMem, outputMem, storeWords_outside _ _ _ _ apart]
    exact body.outside p noStack


theorem serial_result {base : Word} (c : Call base) : SerialResult c (returned (finished c)) :=
  exit_from c (finished c) (body_run c)

end Crypto.Ed25519.FePow.ARM64
