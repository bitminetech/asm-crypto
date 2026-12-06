import Proofs.AES128CTR.ARM64CallReturn
import Proofs.Ed25519FePow.ARM64Entry
import Proofs.Ed25519FePow.ARM64Loop
import Proofs.Ed25519PublicKey.ARM64PowerFrameTrace

namespace Crypto.Ed25519.FePow.ARM64

open Arm64
open Crypto.ARM64.Imported (address_delta caller_outside_delta caller_region_contains_offset caller_region_read
  caller_region_write runDecoded)
open Crypto.AES128CTR.ARM64 (caller_restores)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedPath PowerCopyAccess fieldAt powerCopy_nextPC powerCopy_status
  powerOutput_memory powerOutput_stack powerSeed_memory powerStoreWords_outside shifted_delta)
open Crypto.HMACSHA256.ARM64 (frameMem read64_eq_of_cells savedRegister writeWords_word)
open Crypto.Poly1305.ARM64 (run_append)
open EthLib.Base.ByteOrder (ofLE)


private theorem local_offsets (s : State) (i : Fin 96) :
    let p := s.sp + 64#64 + BitVec.ofNat 64 i.val
    32 ≤ (p - s.sp).toNat ∧ 32 ≤ (p - (s.sp + 32#64)).toNat ∧ 64 ≤ (p - (s.sp - 64#64)).toNat := by
  have offsets : ∀ i : Fin 96,
      32 ≤ (64#64 + BitVec.ofNat 64 i.val).toNat ∧
      32 ≤ (64#64 + BitVec.ofNat 64 i.val - 32#64).toNat ∧
      64 ≤ (64#64 + BitVec.ofNat 64 i.val - (-64#64)).toNat := by decide +kernel
  simp only [BitVec.add_assoc, address_delta]
  rw [BitVec.sub_eq_add_neg s.sp 64#64, shifted_delta, shifted_delta]
  exact offsets i

theorem copy_effect (s : State) (access : PowerCopyAccess s) :
    let out := powerCopied s
    out.status = s.status ∧ out.pc = s.pc + 20#64 ∧ out.sp = s.sp ∧
      out.mem = Crypto.X25519.Add.ARM64.storeWords s.mem (s.readReg64 .x19)
        (Crypto.X25519.Add.ARM64.readWords s.mem (s.sp + 32#64)) := by
  let code := Crypto.Ed25519.PublicKey.ARM64.powerOutput
  let mid := runDecoded code s
  let zero : Instr := .moveWide .W64 .MOVZ .x0 0 0
  have shape : powerOutput = code ++ [zero] := rfl
  unfold powerCopied
  rw [shape, run_append]
  change mid.status = s.status ∧ mid.pc + 4#64 = s.pc + 20#64 ∧ mid.sp = s.sp ∧ _
  refine ⟨powerCopy_status s access, ?_, powerOutput_stack s, powerOutput_memory s access⟩
  rw [show mid.pc = _ from powerCopy_nextPC s access, BitVec.add_assoc]
  rfl

structure ExitPlacement (base : Word) (s : State) : Prop where
  pc : s.pc = base + 128#64
  text : (powerProgram base).CodeLoaded s.mem
  access : PowerCopyAccess s
  copyPC : (powerCopied s).pc = base + 148#64
  copyLive : (powerCopied s).status = .Running
  returnText : (powerProgram base).CodeLoaded (powerCopied s).mem
  restoreAligned : (((powerCopied s).sp + 64#64) &&& 15#64 == 0#64) = true
  restoreReadable : ∀ i : Fin 12, (powerCopied s).mem.canRead
    ((powerCopied s).sp + 64#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true

structure Finished (base : Word) (s : State) : Prop where
  result : RepresentsPower (fieldAt s (s.readReg64 .x0)) (fieldAt s (s.readReg64 .x1))
    (fieldAt (powerReturned (powerFinished base s)) (s.readReg64 .x2))
  status : (powerReturned (powerFinished base s)).readReg64 .x0 = 0#64
  pc : (powerReturned (powerFinished base s)).pc = s.readReg64 .lr
  stack : (powerReturned (powerFinished base s)).sp = s.sp
  live : (powerReturned (powerFinished base s)).status = .Running
  saved : ∀ i : Fin 12, (powerReturned (powerFinished base s)).readReg64 (savedRegister i.val) =
    s.readReg64 (savedRegister i.val)
  exitPlacement : ExitPlacement base (powerFinished base s)
  path : LinkedPath s (powerReturned (powerFinished base s))

attribute [local irreducible] powerLoop powerRound runDecoded

private structure Powered (base : Word) (s : State) : Prop where
  start : Started base s
  loop : LoopCursor base (powerEntered s) 255
  rounds : ∀ (n : Nat) (bound : n < 255),
    PowerRoundPlacement base (powerLoop base (powerEntered s) n) ⟨254 - n, by omega⟩
      (ofLE (fieldAt s (s.readReg64 .x1)))
  path : LinkedPath s (powerFinished base s)

set_option maxRecDepth 8192 in
private theorem run_power {base : Word} (call : Invocation base) : Powered base call.cpu := by
  have start := enter call
  let first := powerEntered call.cpu
  let e := ofLE (fieldAt call.cpu (call.cpu.readReg64 .x1))
  have table := entered_loop_table call start
  have apart := entered_loop_apart call start
  have rounds := loop_placements (base := base) (initial := first) (e := e) start.loop start.cursor table apart
  have loop := loop_cursor (base := base) (initial := first) (e := e) start.loop start.cursor table apart 255 (by decide)
  have path : LinkedPath call.cpu (powerLoop base first 255) := start.path.trans loop.path
  exact ⟨start, loop, rounds, path⟩

private theorem Powered.stack {base s} (run : Powered base s) :
    (powerFinished base s).sp = s.sp - 160#64 :=
  run.loop.stack.trans run.start.stack

private theorem Powered.destination {base s} (run : Powered base s) :
    (powerFinished base s).readReg64 .x19 = s.readReg64 .x2 :=
  run.loop.destination.trans run.start.output

private theorem output_grants {base : Word} (call : Invocation base) (run : Powered base call.cpu) :
    PowerCopyAccess (powerFinished base call.cpu) := by
  let s := call.cpu
  let last := powerFinished base s
  obtain ⟨_, replay⟩ := run.path
  have acc : last.sp + 32#64 = (stackRegion s).base + 96#64 := by
    rw [show last.sp = _ from run.stack, ← stack_pointer s 64 160 (by decide), BitVec.add_assoc]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · unfold State.spAligned
    rw [show last.sp = _ from run.stack, ← run.start.stack]
    exact run.start.loop.slots.aligned
  · intro i
    rw [acc, BitVec.add_assoc, ← BitVec.ofNat_add]
    apply replay.keepsReadable
    exact caller_region_read _ _ call.stack_valid call.stackRead _ _ (by
      change 96 + 8 * i.val + 8 ≤ 224
      have := i.isLt
      omega)
  · intro i
    rw [run.destination]
    apply replay.keepsWritable
    exact caller_region_write _ _ call.outputExtent call.outputWrite _ _ (by
      change 8 * i.val + 8 ≤ 32
      have := i.isLt
      omega)

private structure Copied (base : Word) (s : State) : Prop where
  placement : ExitPlacement base (powerFinished base s)
  stack : (powerCopied (powerFinished base s)).sp = s.sp - 160#64
  savedAddress : (powerCopied (powerFinished base s)).sp + 64#64 = s.sp - 96#64
  path : LinkedPath s (powerCopied (powerFinished base s))

set_option maxRecDepth 8192 in
private theorem run_copy {base : Word} (call : Invocation base) (run : Powered base call.cpu) :
    Copied base call.cpu := by
  let s := call.cpu
  let last := powerFinished base s
  let copied := powerCopied last
  obtain ⟨events, usedTrace⟩ := run.path
  have access := output_grants call run
  have effects := copy_effect last access
  have lastPC : last.pc = base + 128#64 := run.loop.pc
  have lastLive : last.status = .Running := run.loop.live
  have copyLive : copied.status = .Running := effects.1.trans lastLive
  have text := usedTrace.keepsCode call.code
  have copyPath := PowerPath.fragment power_decodes.2.2.2.2.2.2.2.2.1 lastPC text copyLive
  have throughCopy := (show LinkedPath s last from ⟨events, usedTrace⟩).trans copyPath.linked
  obtain ⟨copyEvents, copyTrace⟩ := throughCopy
  have copyStack : copied.sp = s.sp - 160#64 := effects.2.2.1.trans run.stack
  have restoreAddress : copied.sp + 64#64 = s.sp - 96#64 := by
    rw [copyStack, show 160#64 = 96#64 + 64#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]
  have copyAligned : ((copied.sp + 64#64) &&& 15#64 == 0#64) = true := by
    rw [restoreAddress]
    exact beq_iff_eq.mpr call.setupAccess.save.frameAligned
  have restoreRead (i : Fin 12) :
      copied.mem.canRead (copied.sp + 64#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [restoreAddress, ← stack_pointer s 128 96 (by decide), BitVec.add_assoc, ← BitVec.ofNat_add]
    apply copyTrace.keepsReadable
    exact caller_region_read _ _ call.stack_valid call.stackRead _ _ (by
      change 128 + 8 * i.val + 8 ≤ 224
      have := i.isLt
      omega)
  have copyPC : copied.pc = base + 148#64 := by rw [effects.2.1, lastPC, BitVec.add_assoc]; rfl
  exact ⟨⟨lastPC, text, access, copyPC, copyLive, copyTrace.keepsCode call.code, copyAligned, restoreRead⟩,
    copyStack, restoreAddress, ⟨copyEvents, copyTrace⟩⟩

set_option maxRecDepth 8192 in
private theorem setup_saved_cell {base : Word} (call : Invocation base) (j : Fin 96) :
    let s := call.cpu
    let initial := powerEntered s
    let p := initial.sp + 64#64 + BitVec.ofNat 64 j.val
    initial.mem.cells p = (frameMem s 96#64).cells p := by
  let s := call.cpu
  let initial := powerEntered s
  let p := initial.sp + 64#64 + BitVec.ofNat 64 j.val
  let saved := powerSaved s
  have savedMem : saved.mem = frameMem s 96#64 := (save_frame s call.setupAccess.save).2
  have seed := powerSeed_memory true saved (seed_grants s call.setupAccess)
  have seedSP : saved.sp = initial.sp := (show initial.sp = saved.sp from seed.1).symm
  have gap := local_offsets initial j
  have right : 32 ≤ (p - (saved.sp + 32#64)).toNat := by rw [seedSP]; exact gap.2.1
  have left : 32 ≤ (p - saved.sp).toNat := by rw [seedSP]; exact gap.1
  change initial.mem.cells p = _
  rw [show initial.mem = _ from seed.2]
  rw [powerStoreWords_outside _ _ _ _ right, powerStoreWords_outside _ _ _ _ left, savedMem]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem saved_cell {base : Word} (call : Invocation base) (run : Powered base call.cpu)
    (copied : Copied base call.cpu) (j : Fin 96) :
    let s := call.cpu
    let p := s.sp - 96#64 + BitVec.ofNat 64 j.val
    (powerCopied (powerFinished base s)).mem.cells p = (frameMem s 96#64).cells p := by
  let s := call.cpu
  let initial := powerEntered s
  let last := powerFinished base s
  let p := s.sp - 96#64 + BitVec.ofNat 64 j.val
  have onStack : (stackRegion s).Contains p := by
    unfold p
    rw [← stack_pointer s 128 96 (by decide), BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ call.stack_valid _ (by
      change 128 + j.val < 224
      have := j.isLt
      omega)
  have outside : 32 ≤ (p - last.readReg64 .x19).toNat := by
    rw [run.destination]
    exact caller_outside_delta _ call.outputExtent p (fun included => call.stackOutput p ⟨onStack, included⟩)
  have top : initial.sp + 64#64 = s.sp - 96#64 := by
    rw [run.start.stack, show 160#64 = 96#64 + 64#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]
  have addr : p = initial.sp + 64#64 + BitVec.ofNat 64 j.val := by rw [top]
  have gap := local_offsets initial j
  let frameAddress := initial.sp + 64#64 + BitVec.ofNat 64 j.val
  have loopKeeps : (powerLoop base (powerEntered s) 255).mem.cells frameAddress = initial.mem.cells frameAddress :=
    run.loop.keepsCell frameAddress gap.2.1 gap.2.2
  have position : last = powerLoop base (powerEntered s) 255 := rfl
  have atFrameAddress : last.mem.cells frameAddress = initial.mem.cells frameAddress :=
    (congrArg (fun state : State => state.mem.cells frameAddress) position).trans loopKeeps
  have keep : last.mem.cells p = initial.mem.cells p :=
    (congrArg (fun address => last.mem.cells address) addr).trans
      (atFrameAddress.trans (congrArg (fun address => initial.mem.cells address) addr.symm))
  have initialCell : initial.mem.cells p = (frameMem s 96#64).cells p :=
    (congrArg (fun address => initial.mem.cells address) addr).trans
      ((setup_saved_cell call j).trans (congrArg (fun address => (frameMem s 96#64).cells address) addr.symm))
  let words := Crypto.X25519.Add.ARM64.readWords last.mem (last.sp + 32#64)
  let stored := Crypto.X25519.Add.ARM64.storeWords last.mem (last.readReg64 .x19) words
  have memory : (powerCopied last).mem = stored := (copy_effect last copied.placement.access).2.2.2
  have afterCopy : (powerCopied last).mem.cells p = last.mem.cells p :=
    (congrArg (fun m : Memory => m.cells p) memory).trans
      (powerStoreWords_outside last.mem (last.readReg64 .x19) p words outside)
  exact afterCopy.trans (keep.trans initialCell)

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

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem finish {base : Word} (call : Invocation base) : Finished base call.cpu := by
  let s := call.cpu
  let last := powerFinished base s
  let copy := powerCopied last
  have run := run_power call
  have copied := run_copy call run
  have regularSP : copy.sp = s.sp - 96#64 - 64#64 := by
    rw [copied.stack, BitVec.sub_sub]
    rfl
  have reads (i : Fin 12) : copy.mem.canRead (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    have address := congrArg (· + BitVec.ofNat 64 (8 * i.val)) copied.savedAddress
    exact (congrArg (fun p => copy.mem.canRead p 8) address).symm.trans (copied.placement.restoreReadable i)
  have words : ∀ i : Fin 12, copy.mem.read64 (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) =
      s.readReg64 (savedRegister i.val) := saved_word s copy.mem (saved_cell call run copied)
  have abi := caller_restores s copy 64#12 call.setupAccess.save.frameAligned reads words regularSP
    (copied.placement.copyLive.trans call.live.symm)
  have returnLive : (powerReturned last).status = .Running := abi.2.2.1.trans call.live
  have returnPath := PowerPath.fragment power_decodes.2.2.2.2.2.2.2.2.2 copied.placement.copyPC
    copied.placement.returnText returnLive
  have result := returned_reference base s call.setupAccess call.exponentFits run.rounds copied.placement.access
    run.destination copied.placement.restoreAligned copied.placement.restoreReadable
  exact ⟨result.1, result.2, abi.1, abi.2.1, returnLive, abi.2.2.2.2, copied.placement,
    copied.path.trans returnPath.linked⟩

end Crypto.Ed25519.FePow.ARM64
