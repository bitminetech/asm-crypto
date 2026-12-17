import Proofs.BlsG2Uncompress.ARMFlags
import Proofs.BlsG2Uncompress.ARMInfinityBytes
import Proofs.BlsG2Uncompress.ARMDispatchTrace
import Proofs.BlsG2Uncompress.ARMLocalMemory
import Proofs.BlsFp2Sqrt.ARMBranch

namespace Crypto.BlsG2Uncompress.ARM64

open Arm64 (State Instr)
open Crypto.Baseline
open Crypto.ARM64.Imported (InstructionObservation instructionObservation runDecoded caller_region_read
  caller_region_contains_offset read8_of_cell)
open Crypto.ARM64.Linked (LinkedExecution Operation)
open Crypto.AES128CTR.ARM64 (decoded_register_frame)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (decodeAt routineImage)
open Crypto.HMACSHA256.ARM64 (frameMem)

abbrev validInfinity (s : State) : Prop :=
  wireHeader s = 0xc0#8 ∧ tailValue s.mem (input s).base = 0#64

def infinityOffset (s : State) : Nat := if validInfinity s then 0xb0 else 0x2f0

private theorem compare_checked : Checked 0x34 compareInfinityHeader := infinity_header_checked
private theorem scan_checked : Checked 0x3c scanInfinityTail := tail_scan_checked

private theorem scan_reads {base : Address} (c : Invocation base) {s : State}
    (cur : Cursor base c.cpu s 0x3c) (ctx : Context base c.cpu s) :
    ScanReads s.mem (s.readReg64 .x19) := by
  have read (offset width : Nat) (fits : offset + width ≤ 96) :
      s.mem.canRead (s.readReg64 .x19 + BitVec.ofNat 64 offset) width = true := by
    rw [cur.inputPointer]
    exact caller_region_read _ _ c.inputValid (fun p h => ctx.read p (c.readInput p h)) offset width fits
  exact ⟨read 1 1 (by decide), read 2 2 (by decide), read 4 4 (by decide), read 8 8 (by decide),
    read 16 8 (by decide), read 24 8 (by decide), read 32 8 (by decide), read 40 8 (by decide),
    read 48 8 (by decide), read 56 8 (by decide), read 64 8 (by decide), read 72 8 (by decide),
    read 80 8 (by decide), read 88 8 (by decide)⟩

private theorem same_tail_zero {base : Address} (c : Invocation base) {s : State}
    (ctx : Context base c.cpu s) :
    tailValue s.mem (input c.cpu).base = 0#64 ↔ tailValue c.cpu.mem (input c.cpu).base = 0#64 := by
  have bytes : readMemoryBytes s.mem (input c.cpu).base = readMemoryBytes c.cpu.mem (input c.cpu).base := by
    apply Vector.ext
    intro i inside
    simp only [readMemoryBytes, Vector.getElem_ofFn]
    have held := caller_region_contains_offset (input c.cpu) c.inputValid i inside
    rw [read8_of_cell _ (ctx.keepsInput _ held)]
  change tailValue s.mem (input c.cpu).base = 0 ↔ tailValue c.cpu.mem (input c.cpu).base = 0
  rw [tail_value_eq, tail_value_eq, bytes]

private def rejectNonzero : Instr := .cbz .W64 true .x9 0x244

private theorem reject_decodes : decodeAt (routineImage arm64Instructions) 0xac = some rejectNonzero := by
  decide +kernel

private def keepHeader (i : Nat) : Bool := i == 21

def infinityEntryEvents (base : Address) (s : State) : List InstructionObservation :=
  headEvents base s.sp (input s).base ++ headerBranchEvents base (workingStack s) (wireHeader s)

def infinityTailEvent (base sp : Address) (zero : Bool) : InstructionObservation :=
  ⟨base + 0xac, base + (if zero then 0xb0 else 0x2f0), sp, sp, []⟩

def infinityRouteEvents (base : Address) (s : State) : List InstructionObservation :=
  let front := infinityHeaderEvents (base + 0x34) (workingStack s) (wireHeader s == 192#8)
  if wireHeader s = 192#8 then
    (front ++ scanEvents (base + 0x3c) (workingStack s) (input s).base) ++
      [infinityTailEvent base (workingStack s) (tailValue s.mem (input s).base == 0#64)]
  else front

structure InfinityDispatch (base : Address) (origin out : State) : Prop where
  cursor : Cursor base origin out (infinityOffset origin)
  context : Context base origin out
  memory : out.mem = frameMem origin 96#64

set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
theorem dispatch_infinity_traced {base : Address} (c : Invocation base)
    (compressed : (wireHeader c.cpu).getLsbD 7 = true)
    (infinity : (wireHeader c.cpu).getLsbD 6 = true) :
    ∃ out, LinkedExecution (imageAt base) c.cpu
        (infinityEntryEvents base c.cpu ++ infinityRouteEvents base c.cpu) out ∧
      InfinityDispatch base c.cpu out := by
  obtain ⟨entry, headerRun, visit⟩ := dispatch_trace c
  have entryRun : LinkedExecution (imageAt base) c.cpu (infinityEntryEvents base c.cpu) entry := headerRun
  have choice := visit.cursor
  have pc : entry.pc = base + BitVec.ofNat 64 0x34 := by
    rw [choice.pc]
    simp only [lane, compressed, infinity, if_true, laneOffset]
  have entryMem := visit.memory
  have ctx := visit.context
  let compared := runDecoded compareInfinityHeader entry
  have cmp := compare_infinity_effect entry
  obtain ⟨compareEvents, compareReplay, headerCompare⟩ :=
    wrapper_segment compare_checked pc (ctx.loaded .wrapper) (cmp.live.trans choice.live)
  have same (p : Address) : compared.mem.cells p = entry.mem.cells p :=
    congrArg (fun m : Arm64.Memory => m.cells p) cmp.memory
  have cmpCtx := ctx.advance headerCompare (fun p _ => same p) (fun p _ => same p)
  have reg (r : BitVec 5) : compared.readReg64 (.gpr r) = entry.readReg64 (.gpr r) := by
    unfold State.readReg64
    rw [cmp.regs]
  have header : entry.readReg32 .x21 = (wireHeader c.cpu).zeroExtend 32 := by
    change (entry.readReg64 .x21).setWidth 32 = _
    rw [choice.header]
    simp [wireHeader, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)]
  have headerEq : entry.readReg32 .x21 = 192#32 ↔ wireHeader c.cpu = 192#8 := by
    rw [header]
    constructor
    · intro h
      apply BitVec.eq_of_toNat_eq
      have v := congrArg BitVec.toNat h
      simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth] at v
      change (wireHeader c.cpu).toNat % (2 ^ 32) = 192 at v
      rwa [Nat.mod_eq_of_lt ((wireHeader c.cpu).isLt.trans (by decide : 2 ^ 8 < 2 ^ 32))] at v
    · intro h
      rw [h]
      rfl
  have compareFlag : (entry.readReg32 .x21 == 192#32) = (wireHeader c.cpu == 192#8) := by
    apply Bool.eq_iff_iff.mpr
    simpa only [beq_iff_eq] using headerEq
  have comparedEvents : compareEvents = infinityHeaderEvents (base + 0x34) (workingStack c.cpu)
      (wireHeader c.cpu == 192#8) := by
    rw [Crypto.BlsG2Neg.ARM64.replay_observes compareReplay, compare_infinity_events, pc, choice.stack, compareFlag]
    rfl
  by_cases correct : wireHeader c.cpu = 192#8
  · have atScan : compared.pc = base + BitVec.ofNat 64 0x3c := by
      rw [cmp.pc, if_pos (headerEq.mpr correct), pc, BitVec.add_assoc]
      rfl
    have cur : Cursor base c.cpu compared 0x3c :=
      ⟨atScan, cmp.stack.trans choice.stack, (reg 19).trans choice.inputPointer,
        (reg 20).trans choice.outputPointer, (reg 21).trans choice.header, cmp.live.trans choice.live⟩
    let scanned := runDecoded scanInfinityTail compared
    have scan := scan_effect compared (scan_reads c cur cmpCtx)
    obtain ⟨scanSeen, scanReplay, scanRun⟩ := wrapper_segment scan_checked cur.pc (cmpCtx.loaded .wrapper)
      (scan.live.trans cur.live)
    have scannedEvents : scanSeen = scanEvents (base + 0x3c) (workingStack c.cpu) (input c.cpu).base := by
      rw [Crypto.BlsG2Neg.ARM64.replay_observes scanReplay, scan_observations compared (scan_reads c cur cmpCtx),
        cur.pc, cur.stack, cur.inputPointer]
      rfl
    have eqMem (p : Address) : scanned.mem.cells p = compared.mem.cells p :=
      congrArg (fun m : Arm64.Memory => m.cells p) scan.memory
    have scannedCtx := cmpCtx.advance scanRun (fun p _ => eqMem p) (fun p _ => eqMem p)
    have scanPC : scanned.pc = base + BitVec.ofNat 64 0xac := by
      rw [scan.pc, cur.pc, BitVec.add_assoc]
      rfl
    have scanHeader := (decoded_register_frame keepHeader scanInfinityTail compared (by decide +kernel)).regs 21 (by decide)
    have folded : scanned.readReg64 .x9 = 0#64 ↔ tailValue c.cpu.mem (input c.cpu).base = 0#64 := by
      rw [scan.value, cur.inputPointer]
      exact same_tail_zero c cmpCtx
    let out := execute rejectNonzero scanned
    have effect : out =
        if scanned.readReg64 .x9 = 0 then scanned.advancePC else scanned.setPC (scanned.pc + 0x244) := by
      exact nonzero_test scanned .x9 0x244
    have live : out.status = .Running := by
      rw [effect]
      split <;> exact scan.live.trans cur.live
    have reject := wrapper_step
      (Operation.pure (Crypto.BlsFp2Sqrt.ARM64.compare_branch_pure true .x9 0x244))
      scanPC (by decide) reject_decodes (scannedCtx.loaded .wrapper) (scan.live.trans cur.live) live
    have branchMem : out.mem = scanned.mem := by rw [effect]; split <;> rfl
    have last := scannedCtx.advance reject
      (fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) branchMem)
      (fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) branchMem)
    have tailSeen : instructionObservation rejectNonzero scanned =
        infinityTailEvent base (workingStack c.cpu) (tailValue c.cpu.mem (input c.cpu).base == 0#64) := by
      have sp : scanned.sp = c.cpu.sp - 496#64 := scan.sp.trans cur.stack
      unfold infinityTailEvent
      change (⟨scanned.pc, out.pc, scanned.sp, out.sp, []⟩ : InstructionObservation) = _
      rw [scanPC, sp, effect]
      by_cases zero : tailValue c.cpu.mem (input c.cpu).base = 0#64
      · simp [zero, if_pos (folded.mpr zero), State.advancePC, scanPC, sp, workingStack, BitVec.add_assoc]
      · simp [zero, if_neg (fun h => zero (folded.mp h)), State.setPC, scanPC, sp, workingStack, BitVec.add_assoc]
    have traced := (headerCompare.append scanRun).append reject
    change instructionObservation (.cbz .W64 true .x9 0x244) scanned = _ at tailSeen
    rw [comparedEvents, scannedEvents, tailSeen] at traced
    have route : LinkedExecution (imageAt base) entry (infinityRouteEvents base c.cpu) out := by
      rw [infinityRouteEvents, if_pos correct]
      exact traced
    refine ⟨out, entryRun.append route, ⟨⟨?_, ?_, ?_, ?_, ?_, live⟩,
      last, branchMem.trans (scan.memory.trans (cmp.memory.trans entryMem))⟩⟩
    · rw [effect]
      unfold infinityOffset validInfinity
      by_cases zero : tailValue c.cpu.mem (input c.cpu).base = 0#64
      · simp [if_pos (folded.mpr zero), zero, correct, State.advancePC, State.setPC, scanPC, BitVec.add_assoc]
      · simp [if_neg (fun h => zero (folded.mp h)), zero, correct, State.advancePC, State.setPC, scanPC, BitVec.add_assoc]
    · rw [effect]
      split <;> exact scan.sp.trans cur.stack
    · rw [effect]
      split <;> exact scan.input.trans cur.inputPointer
    · rw [effect]
      split <;> exact scan.output.trans cur.outputPointer
    · rw [effect]
      split <;> exact scanHeader.trans cur.header
  · have fail : compared.pc = base + BitVec.ofNat 64 (infinityOffset c.cpu) := by
      rw [cmp.pc, if_neg (fun h => correct (headerEq.mp h)), pc, BitVec.add_assoc]
      simp [infinityOffset, validInfinity, correct]
    have route : LinkedExecution (imageAt base) entry (infinityRouteEvents base c.cpu) compared := by
      rw [infinityRouteEvents, if_neg correct, ← comparedEvents]
      exact headerCompare
    exact ⟨compared, entryRun.append route,
      ⟨⟨fail, cmp.stack.trans choice.stack, (reg 19).trans choice.inputPointer, (reg 20).trans choice.outputPointer,
        (reg 21).trans choice.header, cmp.live.trans choice.live⟩, cmpCtx, cmp.memory.trans entryMem⟩⟩

theorem dispatch_infinity {base : Address} (c : Invocation base)
    (compressed : (wireHeader c.cpu).getLsbD 7 = true) (infinity : (wireHeader c.cpu).getLsbD 6 = true) :
    ∃ out events, LinkedExecution (imageAt base) c.cpu events out ∧ InfinityDispatch base c.cpu out := by
  obtain ⟨out, path, result⟩ := dispatch_infinity_traced c compressed infinity
  exact ⟨out, _, path, result⟩

#print axioms dispatch_infinity_traced
#print axioms dispatch_infinity

end Crypto.BlsG2Uncompress.ARM64
