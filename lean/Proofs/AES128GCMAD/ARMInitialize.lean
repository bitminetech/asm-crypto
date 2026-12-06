import Proofs.AES128GCMAD.ARMSchedule
import Proofs.AES128GCMAE.ARMInitialize
import Proofs.AES128GCMAE.ARMInitTiming

namespace Crypto.AES128GCMAD.ARM64

open Arm64 Crypto.Baseline
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ARM64.Imported (runDecoded InstructionObservation caller_region_read caller_region_write addWithCarry64_add)
open Crypto.AES128GCMAE.ARM64 (Addr workspaceBase ivBuffer zeroBlocks nonceBlocks dataCounter prepareEncryption addOffset
  zeroPair hashArea blockArea counterArea EmptyAccess NonceAccess emptyBlocks nonceMemory counterMemory ivHigh ivLow
  zero_blocks_effect nonce_block_effect counter_effect zeroBlockTrace nonceBlockTrace counterTrace prepareBlockTrace
  zero_blocks_trace nonce_blocks_trace counter_trace prepare_blocks_trace)

theorem workspace_write {base : Addr} (call : Invocation base) {s : State} {events : List InstructionObservation}
    (run : LinkedExecution (imageAt base) call.cpu events s) (sp : s.sp = workspaceBase call.cpu)
    (off width : Nat) (fits : off + width ≤ 912) : s.mem.canWrite (s.sp + BitVec.ofNat 64 off) width = true := by
  rw [sp]
  let region : Region := ⟨workspaceBase call.cpu + BitVec.ofNat 64 off, width⟩
  have write (p : Addr) (hit : region.Contains p) : s.mem.canWrite p 1 = true :=
    write_of_run run (call.stackAccess.writes p (slot_inside call off width fits p hit))
  have grant := caller_region_write s.mem region (slot_valid call off width fits) write 0 width (by simp [region])
  simpa only [region, BitVec.add_zero] using grant

private theorem prepare_encryption (s : State) (lo : s.mem.canWrite (hashArea s) 8 = true)
    (hi : s.mem.canWrite (hashArea s + 8#64) 8 = true) :
    let out := runDecoded prepareEncryption s
    out.readReg64 .x0 = s.sp ∧ out.readReg64 .x1 = blockArea s ∧
      out.mem = (s.mem.write64 (hashArea s) 0#64).write64 (hashArea s + 8#64) 0#64 ∧
      out.sp = s.sp ∧ out.status = s.status ∧ out.pc = s.pc + 16#64 := by
  simp only [hashArea, BitVec.add_assoc, BitVec.reduceAdd] at lo hi
  simp (config := {decide := true}) [prepareEncryption, hashArea, blockArea, addOffset, zeroPair, runDecoded,
    execInstWithSvc, execAddSubImm, execStp, evalAddSub, addWithCarry64_add, State.readReg, State.writeReg,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes, Memory.writeSized,
    Reg.x0, Reg.x1, Reg.x9, lo, hi, BitVec.add_assoc]

def initialBlockEvents (base stack iv : Addr) : List InstructionObservation :=
  ((zeroBlockTrace (base + 0x68#64) stack ++ nonceBlockTrace (base + 0x78#64) stack iv (stack + 704#64)) ++
    counterTrace (base + 0x90#64) stack) ++ prepareBlockTrace (base + 0xa4#64) stack

structure BlocksReady {base : Addr} (call : Invocation base) (s zeroed nonce counter out : State) : Prop where
  pc : out.pc = base + 0xb4#64
  stack : out.sp = workspaceBase call.cpu
  running : out.status = .Running
  schedule : out.readReg64 .x0 = workspaceBase call.cpu
  blocks : out.readReg64 .x1 = workspaceBase call.cpu + 704#64
  zeroedStack : zeroed.sp = workspaceBase call.cpu
  nonceStack : nonce.sp = workspaceBase call.cpu
  counterStack : counter.sp = workspaceBase call.cpu
  blockPointer : zeroed.readReg64 .x9 = workspaceBase call.cpu + 704#64
  zeroedMem : zeroed.mem = emptyBlocks s
  ivPointer : zeroed.readReg64 .x20 = call.cpu.readReg64 .x1
  nonceHigh : nonce.readReg64 .x10 = ivHigh zeroed
  nonceLow : nonce.readReg64 .x11 = ivLow zeroed
  nonceMem : nonce.mem = nonceMemory zeroed
  counterMem : counter.mem = counterMemory nonce
  finalMem : out.mem = (counter.mem.write64 (hashArea counter) 0#64).write64 (hashArea counter + 8#64) 0#64

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem initialize_blocks {base : Addr} (call : Invocation base) {entry s : State} {events : List InstructionObservation}
    (start : LinkedExecution (imageAt base) call.cpu events s) (ready : ReadyState call entry)
    (schedule : ScheduleReady call entry s) :
    let zero := runDecoded zeroBlocks s
    let nonce := runDecoded nonceBlocks zero
    let counter := runDecoded dataCounter nonce
    let out := runDecoded prepareEncryption counter
    ∃ obs, LinkedExecution (imageAt base) s obs out ∧ BlocksReady call s zero nonce counter out ∧ obs.length ≤ 19 ∧
      obs = initialBlockEvents base (workspaceBase call.cpu) (call.cpu.readReg64 .x1) := by
  let z := runDecoded zeroBlocks s
  let n := runDecoded nonceBlocks z
  let c := runDecoded dataCounter n
  let t := runDecoded prepareEncryption c
  have zeroGrants : EmptyAccess s := by
    refine ⟨workspace_write call start schedule.stack 704 8 (by decide), ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [blockArea, BitVec.add_assoc, BitVec.reduceAdd]
    · exact workspace_write call start schedule.stack 712 8 (by decide)
    · exact workspace_write call start schedule.stack 736 8 (by decide)
    · exact workspace_write call start schedule.stack 744 8 (by decide)
    · exact workspace_write call start schedule.stack 752 8 (by decide)
    · exact workspace_write call start schedule.stack 760 8 (by decide)
  obtain ⟨zMem, zBlock, zIv, zLive, zSP, zPC⟩ := zero_blocks_effect s zeroGrants
  have zAt : z.pc = base + 0x78#64 := by rw [zPC, schedule.pc, BitVec.add_assoc]; rfl
  have zStack : z.sp = workspaceBase call.cpu := zSP.trans schedule.stack
  obtain ⟨_, zReplay, zRun⟩ := wrapper_fragment fragment_layout.2.1 schedule.pc (call.images.kept start) (zLive.trans schedule.running)
  have throughZero := start.append zRun
  have iv : z.readReg64 .x20 = call.cpu.readReg64 .x1 := zIv.trans ((schedule.saved ⟨3, by decide⟩ (by decide)).trans ready.iv)
  have ivReadable (p : Addr) (hit : (ivBuffer call.cpu).Contains p) : z.mem.canRead p 1 = true :=
    read_of_run throughZero (call.ivAccess.bytes p hit)
  have nonceGrants : NonceAccess z := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [iv]
      simpa only [ivBuffer, BitVec.add_zero] using
        caller_region_read z.mem _ call.ivAccess.valid ivReadable 0 8 (by change 8 ≤ 12; decide)
    · rw [iv]
      exact caller_region_read z.mem _ call.ivAccess.valid ivReadable 8 4 (by change 12 ≤ 12; decide)
    · rw [zBlock, blockArea, ← zSP, BitVec.add_assoc]
      exact workspace_write call throughZero zStack 720 8 (by decide)
    · rw [zBlock, blockArea, ← zSP, BitVec.add_assoc]
      exact workspace_write call throughZero zStack 728 4 (by decide)
    · rw [zBlock, blockArea, ← zSP, BitVec.add_assoc]
      exact workspace_write call throughZero zStack 732 4 (by decide)
  obtain ⟨nMem, hiWord, loWord, nLive, nSP, nPC⟩ := nonce_block_effect z nonceGrants
  have nAt : n.pc = base + 0x90#64 := by rw [nPC, zAt, BitVec.add_assoc]; rfl
  have nStack : n.sp = workspaceBase call.cpu := nSP.trans zStack
  have nRunning := nLive.trans (zLive.trans schedule.running)
  obtain ⟨_, nReplay, nRun⟩ := wrapper_fragment fragment_layout.2.2.1 zAt (call.images.kept throughZero) nRunning
  have throughNonce := throughZero.append nRun
  have first : n.mem.canWrite (counterArea n) 8 = true := workspace_write call throughNonce nStack 800 8 (by decide)
  have second : n.mem.canWrite (counterArea n + 8#64) 4 = true := by
    rw [counterArea, BitVec.add_assoc]
    exact workspace_write call throughNonce nStack 808 4 (by decide)
  have last : n.mem.canWrite (counterArea n + 12#64) 4 = true := by
    rw [counterArea, BitVec.add_assoc]
    exact workspace_write call throughNonce nStack 812 4 (by decide)
  obtain ⟨cMem, cLive, cSP, cPC⟩ := counter_effect n first second last
  have cAt : c.pc = base + 0xa4#64 := by rw [cPC, nAt, BitVec.add_assoc]; rfl
  have cStack : c.sp = workspaceBase call.cpu := cSP.trans nStack
  have cRunning := cLive.trans nRunning
  obtain ⟨_, cReplay, cRun⟩ := wrapper_fragment fragment_layout.2.2.2.1 nAt (call.images.kept throughNonce) cRunning
  have throughCounter := throughNonce.append cRun
  have writable : c.mem.canWrite (hashArea c) 8 = true := workspace_write call throughCounter cStack 768 8 (by decide)
  have writableHi : c.mem.canWrite (hashArea c + 8#64) 8 = true := by
    rw [hashArea, BitVec.add_assoc]
    exact workspace_write call throughCounter cStack 776 8 (by decide)
  obtain ⟨tKey, tBlocks, tMem, tSP, tLive, tPC⟩ := prepare_encryption c writable writableHi
  have tAt : t.pc = base + 0xb4#64 := by rw [tPC, cAt, BitVec.add_assoc]; rfl
  have tRunning := tLive.trans cRunning
  obtain ⟨_, tReplay, tRun⟩ := wrapper_fragment fragment_layout.2.2.2.2.1 cAt (call.images.kept throughCounter) tRunning
  refine ⟨_, ((zRun.append nRun).append cRun).append tRun, ⟨tAt, tSP.trans cStack, tRunning,
    tKey.trans cStack, tBlocks.trans (congrArg (· + 704#64) cStack), zStack, nStack, cStack,
    zBlock.trans (congrArg (· + 704#64) schedule.stack), zMem, iv, hiWord, loWord, nMem, cMem, tMem⟩, ?_, ?_⟩
  · rw [List.length_append, List.length_append, List.length_append, zReplay.event_count, nReplay.event_count,
      cReplay.event_count, tReplay.event_count]
    decide +kernel
  · rw [zReplay.decoded_events, nReplay.decoded_events, cReplay.decoded_events, tReplay.decoded_events,
      zero_blocks_trace s zeroGrants, nonce_blocks_trace z nonceGrants, counter_trace n first second last,
      prepare_blocks_trace c writable writableHi, schedule.pc, schedule.stack, zAt, zStack, iv, zBlock,
      blockArea, schedule.stack, nAt, nStack, cAt, cStack]
    rfl

end Crypto.AES128GCMAD.ARM64
