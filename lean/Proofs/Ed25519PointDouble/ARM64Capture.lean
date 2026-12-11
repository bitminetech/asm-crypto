import Proofs.Ed25519PointDouble.ARM64Entry

namespace Crypto.Ed25519.PointDouble.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (callerEnter reserveLocals run_append fragment_replay checkStraightLine_permitted)
open Crypto.HMACSHA256.ARM64 (enteredState frameMem writeWords writeWords_canRead writeWords_canWrite)
open Crypto.Ed25519.PublicKey.ARM64 (snapshotCoordinate snapshotSrc snapshotDst CoordinateSnapshotGrant copiedCoordinate)

set_option maxRecDepth 12000
set_option maxHeartbeats 2500000

def pointers : List Instr :=
  [.logicalShift .W64 .ORR .x19 .xzr .x1 .LSL 0, .addSubImm .W64 .ADD .x15 .sp 0 false]

def snapshot (s : State) : Nat → State
  | 0 => s
  | n + 1 => runDecoded (snapshotCoordinate .x0 (32 * n) (32 * n)) (snapshot s n)

def pointersSet (s : State) := runDecoded pointers (saved s)

def captured (s : State) := snapshot (pointersSet s) 4

structure CaptureRegisters (before after : State) (n : Nat) : Prop where
  sp : after.sp = before.sp
  input : after.readReg64 .x0 = before.readReg64 .x0
  output : after.readReg64 .x19 = before.readReg64 .x19
  temp : after.readReg64 .x15 = before.readReg64 .x15
  pc : after.pc = before.pc + BitVec.ofNat 64 (24 * n)
  status : after.status = before.status

theorem copyStep (s : State) (offset : Nat) (grants : CoordinateSnapshotGrant s .x0 offset offset) :
    let t := runDecoded (snapshotCoordinate .x0 offset offset) s
    CaptureRegisters s t 1 ∧
      t.mem = writeWords s.mem (snapshotDst s offset)
        (fun i => s.mem.read64 (snapshotSrc s .x0 offset + BitVec.ofNat 64 (8 * i))) 4 := by
  have r0 := grants.read 0
  have r1 := grants.read 1
  have r2 := grants.read 2
  have r3 := grants.read 3
  have w0 := grants.write 0
  have w1 := grants.write 1
  have w2 := grants.write 2
  have w3 := grants.write 3
  simp (config := {decide := true}) [snapshotSrc, snapshotDst, State.readReg64, RegFile.read,
    BitVec.add_assoc] at r0 r1 r2 r3 w0 w1 w2 w3
  constructor
  · constructor <;>
      simp (config := {decide := true}) [snapshotCoordinate, runDecoded,
        Arm64.execInstWithSvc, Arm64.execLdp, Arm64.execStp, Arm64.execAddSubImm,
        Arm64.evalAddSub, addWithCarry64_add, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
        Arm64.AddrMode.baseReg, Arm64.evalAddrMode, State.readReg64, State.writeReg,
        State.writeReg64, State.readReg, RegFile.read, RegFile.write,
        State.advancePC, State.setMem, Arm64.Memory.readSized, Arm64.Memory.writeSized,
        r0, r1, r2, r3, w0, w1, w2, w3, BitVec.add_assoc]
  · simp (config := {decide := true}) [snapshotCoordinate, snapshotSrc, snapshotDst, writeWords,
        runDecoded, Arm64.execInstWithSvc, Arm64.execLdp, Arm64.execStp, Arm64.execAddSubImm,
        Arm64.evalAddSub, addWithCarry64_add, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
        Arm64.AddrMode.baseReg, Arm64.evalAddrMode, State.readReg64, State.writeReg,
        State.writeReg64, State.readReg, RegFile.read, RegFile.write,
        State.advancePC, State.setMem, Arm64.Memory.readSized, Arm64.Memory.writeSized,
        r0, r1, r2, r3, w0, w1, w2, w3, BitVec.add_assoc]

theorem pointer_geometry {base : Word} (c : Invocation base) :
    let q := pointersSet c.cpu
    q.sp = c.cpu.sp - 480#64 ∧ q.readReg64 .x0 = c.cpu.readReg64 .x0 ∧
    q.readReg64 .x19 = c.cpu.readReg64 .x1 ∧ q.readReg64 .x15 = q.sp ∧
    q.mem = frameMem c.cpu 96#64 ∧ q.pc = base + 40#64 ∧ q.status = .Running := by
  unfold pointersSet
  rw [c.saved_effect]
  simp (config := {decide := true}) [pointers, enteredState, reserveLocals, runDecoded,
    Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.evalLogical, Arm64.execAddSubImm, Arm64.evalAddSub,
    addWithCarry64_add, Arm64.shiftVal, Arm64.shift64, State.readReg64, State.readReg,
    State.writeReg64, State.writeReg, State.advancePC, State.setPC, State.setMem, RegFile.read, RegFile.write,
    BitVec.add_assoc, BitVec.sub_sub, c.entry, c.live]

theorem snapshotCode (s : State) (n : Nat) :
    snapshot s n = runDecoded ((List.range n).flatMap (fun i => snapshotCoordinate .x0 (32 * i) (32 * i))) s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [snapshot, List.range_succ, List.flatMap_append, run_append, ← ih]
    rfl

structure CapturePrefix (s t : State) (n : Nat) : Prop where
  regs : CaptureRegisters s t n
  read : ∀ p w, s.mem.canRead p w = true → t.mem.canRead p w = true
  write : ∀ p w, t.mem.canWrite p w = s.mem.canWrite p w

theorem snapshotGrants {base : Word} (c : Invocation base) (n : Nat) (bound : n < 4)
    (previous : CapturePrefix (pointersSet c.cpu) (snapshot (pointersSet c.cpu) n) n) :
    CoordinateSnapshotGrant (snapshot (pointersSet c.cpu) n) .x0 (32 * n) (32 * n) := by
  let s := pointersSet c.cpu
  let mid := snapshot s n
  have original := pointer_geometry c
  have off : (BitVec.ofNat 12 (32 * n)).zeroExtend 64 = BitVec.ofNat 64 (32 * n) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show 32 * n < 4096 by omega)]
  have address : s.readReg64 .x15 = (stackRegion c.cpu).base + 64#64 := by
    rw [original.2.2.2.1, original.1]
    change c.cpu.sp - 480#64 = c.cpu.sp - 544#64 + 64#64
    bv_omega
  constructor
  · intro j
    rw [snapshotSrc, off, previous.regs.input, original.2.1, BitVec.add_assoc, ← BitVec.ofNat_add]
    have fit := j.isLt
    have can := caller_region_read _ (inputRegion c.cpu) c.inputFits c.inputRead (32 * n + 8 * j.val) 8
      (by change 32 * n + 8 * j.val + 8 ≤ 128; omega)
    have initial := writeWords_canRead c.cpu.mem (c.cpu.sp - 96#64)
      (fun k => c.cpu.readReg64 (Crypto.HMACSHA256.ARM64.savedRegister k)) 12 _ _ can
    exact previous.read _ _ (original.2.2.2.2.1.symm ▸ initial)
  · intro j
    rw [snapshotDst, off, previous.regs.temp, address, previous.write, original.2.2.2.2.1]
    rw [show 64#64 = BitVec.ofNat 64 64 from rfl, BitVec.add_assoc, BitVec.add_assoc,
      ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    unfold frameMem
    rw [writeWords_canWrite]
    have fit := j.isLt
    exact caller_region_write _ _ c.stackValid c.stackWrite _ 8 (by change 64 + (32 * n + 8 * j.val) + 8 ≤ 544; omega)

theorem snapshotPrefix {base : Word} (c : Invocation base) (n : Nat) (bound : n ≤ 4) :
    CapturePrefix (pointersSet c.cpu) (snapshot (pointersSet c.cpu) n) n := by
  let s := pointersSet c.cpu
  induction n with
  | zero => exact ⟨⟨rfl,rfl,rfl,rfl,by change s.pc = s.pc + 0#64; rw [BitVec.add_zero],rfl⟩, fun _ _ => id, fun _ _ => rfl⟩
  | succ n ih =>
    let mid := snapshot s n
    have previous := ih (by omega)
    have grants := snapshotGrants c n (by omega) previous
    have step := copyStep mid (32 * n) grants
    refine ⟨⟨step.1.sp.trans previous.regs.sp, step.1.input.trans previous.regs.input,
      step.1.output.trans previous.regs.output, step.1.temp.trans previous.regs.temp, ?_,
      step.1.status.trans previous.regs.status⟩, ?_, ?_⟩
    · change (runDecoded (snapshotCoordinate .x0 (32 * n) (32 * n)) mid).pc = _
      rw [step.1.pc, show mid.pc = _ from previous.regs.pc, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]
      simp [Nat.mul_succ]
    · intro p w can
      change (runDecoded (snapshotCoordinate .x0 (32 * n) (32 * n)) mid).mem.canRead p w = true
      rw [step.2]
      exact writeWords_canRead _ _ _ _ _ _ (previous.read _ _ can)
    · intro p w
      change (runDecoded (snapshotCoordinate .x0 (32 * n) (32 * n)) mid).mem.canWrite p w = _
      rw [step.2, writeWords_canWrite, previous.write]

theorem captured_regs {base : Word} (c : Invocation base) :
    let out := captured c.cpu
    out.pc = base + 136#64 ∧ out.sp = c.cpu.sp - 480#64 ∧
      out.readReg64 .x19 = c.cpu.readReg64 .x1 ∧ out.status = .Running := by
  have pre := snapshotPrefix c 4 (by decide)
  have h := pointer_geometry c
  refine ⟨?_, pre.regs.sp.trans h.1, pre.regs.output.trans h.2.2.1, pre.regs.status.trans h.2.2.2.2.2.2⟩
  change (snapshot (pointersSet c.cpu) 4).pc = _
  rw [pre.regs.pc, h.2.2.2.2.2.1, BitVec.add_assoc]
  rfl

theorem captureShape (s : State) : runDecoded entryCode s = captured s := by
    unfold captured
    rw [snapshotCode]
    unfold entryCode pointersSet pointers saved
    rw [List.append_assoc, run_append, run_append]

theorem captureReplay {base : Word} (c : Invocation base) :
    Crypto.Poly1305.ARM64.Replay (program base) c.cpu entryCode
      (Crypto.HMACSHA256.ARM64.decodedEvents entryCode c.cpu) (captured c.cpu) := by
  have shape := captureShape c.cpu
  have running : (runDecoded entryCode c.cpu).status = .Running := by
    rw [shape]
    exact (captured_regs c).2.2.2
  obtain ⟨ev, replay⟩ := fragment_replay entry_decodes (by simpa using c.entry) c.text running
  rw [← replay.decoded_events]
  exact shape ▸ replay

theorem capture_path {base : Word} (c : Invocation base) :
    ∃ events, Crypto.ARM64.Linked.LinkedExecution (fun _ : Unit => program base)
      c.cpu events (captured c.cpu) ∧ events.length = 34 ∧
      events = Crypto.HMACSHA256.ARM64.decodedEvents entryCode c.cpu := by
  have replay := captureReplay c
  have run := Crypto.ARM64.Linked.replay_linked (imageAt := fun _ : Unit => program base)
    (routine := ()) replay (checkStraightLine_permitted entry_decodes)
  exact ⟨_, run, replay.event_count.trans (by decide +kernel), rfl⟩

end Crypto.Ed25519.PointDouble.ARM64
