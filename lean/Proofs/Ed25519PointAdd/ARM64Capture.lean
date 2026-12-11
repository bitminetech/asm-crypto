import Proofs.Ed25519PointAdd.ARM64Entry

namespace Crypto.Ed25519.PointAdd.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (callerEnter reserveLocals run_append fragment_replay checkStraightLine_permitted)
open Crypto.HMACSHA256.ARM64 (enteredState frameMem writeWords writeWords_canRead writeWords_canWrite)
open Crypto.Ed25519.PublicKey.ARM64 (snapshotCoordinate snapshotSrc snapshotDst CoordinateSnapshotGrant copiedCoordinate)

set_option maxRecDepth 12000
set_option maxHeartbeats 2500000

def pointers : List Instr :=
  [.logicalShift .W64 .ORR .x19 .xzr .x2 .LSL 0, .addSubImm .W64 .ADD .x15 .sp 0 false]

def source (n : Nat) : Reg := if n < 4 then .x0 else .x1
def sourceOffset (n : Nat) : Nat := 32 * (n % 4)

def snapshot (s : State) : Nat → State
  | 0 => s
  | n + 1 => runDecoded (snapshotCoordinate (source n) (sourceOffset n) (32 * n)) (snapshot s n)

def pointersSet (s : State) := runDecoded pointers (saved s)

def captured (s : State) := snapshot (pointersSet s) 8

structure CaptureRegisters (before after : State) (n : Nat) : Prop where
  sp : after.sp = before.sp
  input : after.readReg64 .x0 = before.readReg64 .x0
  right : after.readReg64 .x1 = before.readReg64 .x1
  output : after.readReg64 .x19 = before.readReg64 .x19
  temp : after.readReg64 .x15 = before.readReg64 .x15
  pc : after.pc = before.pc + BitVec.ofNat 64 (24 * n)
  status : after.status = before.status

theorem copyStep (s : State) (n : Nat)
    (grants : CoordinateSnapshotGrant s (source n) (sourceOffset n) (32 * n)) :
    let t := runDecoded (snapshotCoordinate (source n) (sourceOffset n) (32 * n)) s
    CaptureRegisters s t 1 ∧
      t.mem = writeWords s.mem (snapshotDst s (32 * n))
        (fun i => s.mem.read64 (snapshotSrc s (source n) (sourceOffset n) + BitVec.ofNat 64 (8 * i))) 4 := by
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
  · by_cases isLeft : n < 4 <;>
      simp (config := {decide := true}) [source, isLeft, RegFile.read] at r0 r1 r2 r3 <;>
      constructor <;>
      simp (config := {decide := true}) [snapshotCoordinate, runDecoded,
        Arm64.execInstWithSvc, Arm64.execLdp, Arm64.execStp, Arm64.execAddSubImm,
        Arm64.evalAddSub, addWithCarry64_add, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
        Arm64.AddrMode.baseReg, Arm64.evalAddrMode, State.readReg64, State.writeReg,
        State.writeReg64, State.readReg, RegFile.read, RegFile.write,
        State.advancePC, State.setMem, Arm64.Memory.readSized, Arm64.Memory.writeSized,
        source, isLeft, r0, r1, r2, r3, w0, w1, w2, w3, BitVec.add_assoc]
  · simp (config := {decide := true}) [snapshotCoordinate, snapshotSrc, snapshotDst, writeWords,
        runDecoded, Arm64.execInstWithSvc, Arm64.execLdp, Arm64.execStp, Arm64.execAddSubImm,
        Arm64.evalAddSub, addWithCarry64_add, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
        Arm64.AddrMode.baseReg, Arm64.evalAddrMode, State.readReg64, State.writeReg,
        State.writeReg64, State.readReg, RegFile.read, RegFile.write,
        State.advancePC, State.setMem, Arm64.Memory.readSized, Arm64.Memory.writeSized,
        r0, r1, r2, r3, w0, w1, w2, w3, BitVec.add_assoc]

theorem pointer_geometry {base : Word} (c : Invocation base) :
    let q := pointersSet c.cpu
    q.sp = c.cpu.sp - 672#64 ∧ q.readReg64 .x0 = c.cpu.readReg64 .x0 ∧
    q.readReg64 .x1 = c.cpu.readReg64 .x1 ∧ q.readReg64 .x19 = c.cpu.readReg64 .x2 ∧ q.readReg64 .x15 = q.sp ∧
    q.mem = frameMem c.cpu 96#64 ∧ q.pc = base + 40#64 ∧ q.status = .Running := by
  unfold pointersSet
  rw [c.saved_effect]
  simp (config := {decide := true}) [pointers, enteredState, reserveLocals, runDecoded,
    Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.evalLogical, Arm64.execAddSubImm, Arm64.evalAddSub,
    addWithCarry64_add, Arm64.shiftVal, Arm64.shift64, State.readReg64, State.readReg,
    State.writeReg64, State.writeReg, State.advancePC, State.setPC, State.setMem, RegFile.read, RegFile.write,
    BitVec.add_assoc, BitVec.sub_sub, c.entry, c.live]

theorem snapshotCode (s : State) (n : Nat) :
    snapshot s n = runDecoded ((List.range n).flatMap (fun i => snapshotCoordinate (source i) (sourceOffset i) (32 * i))) s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [snapshot, List.range_succ, List.flatMap_append, run_append, ← ih]
    rfl

structure CapturePrefix (s t : State) (n : Nat) : Prop where
  regs : CaptureRegisters s t n
  read : ∀ p w, s.mem.canRead p w = true → t.mem.canRead p w = true
  write : ∀ p w, t.mem.canWrite p w = s.mem.canWrite p w

theorem snapshotGrants {base : Word} (c : Invocation base) (n : Nat) (bound : n < 8)
    (previous : CapturePrefix (pointersSet c.cpu) (snapshot (pointersSet c.cpu) n) n) :
    CoordinateSnapshotGrant (snapshot (pointersSet c.cpu) n) (source n) (sourceOffset n) (32*n) := by
  let s := pointersSet c.cpu
  have original := pointer_geometry c
  have off : (BitVec.ofNat 12 (32 * n)).zeroExtend 64 = BitVec.ofNat 64 (32 * n) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show 32 * n < 4096 by omega)]
  have readOff : (BitVec.ofNat 12 (sourceOffset n)).zeroExtend 64 =
      BitVec.ofNat 64 (sourceOffset n) := by
    apply BitVec.eq_of_toNat_eq
    simp [sourceOffset, BitVec.toNat_ofNat]
    omega
  have address : s.readReg64 .x15 = (stackRegion c.cpu).base + 64#64 := by
    rw [original.2.2.2.2.1, original.1]
    change c.cpu.sp - 672#64 = c.cpu.sp - 736#64 + 64#64
    bv_omega
  constructor
  · intro j
    have fit := j.isLt
    have size : sourceOffset n + 8 * j.val + 8 ≤ 128 := by unfold sourceOffset; omega
    have can : c.cpu.mem.canRead (c.cpu.readReg64 (source n) +
        BitVec.ofNat 64 (sourceOffset n + 8*j.val)) 8 = true := by
      by_cases hn : n < 4
      · simp only [source, if_pos hn]
        exact caller_region_read _ _ c.inputFits c.inputRead _ 8 size
      · simp only [source, if_neg hn]
        exact caller_region_read _ _ c.rightFits c.rightRead _ 8 size
    have reg : (snapshot s n).readReg64 (source n) = c.cpu.readReg64 (source n) := by
      by_cases hn : n < 4
      · simp only [source, if_pos hn]; exact previous.regs.input.trans original.2.1
      · simp only [source, if_neg hn]; exact previous.regs.right.trans original.2.2.1
    rw [snapshotSrc, readOff, reg, BitVec.add_assoc, ← BitVec.ofNat_add]
    have initial := writeWords_canRead c.cpu.mem (c.cpu.sp - 96#64)
      (fun k => c.cpu.readReg64 (Crypto.HMACSHA256.ARM64.savedRegister k)) 12 _ _ can
    exact previous.read _ _ (original.2.2.2.2.2.1.symm ▸ initial)
  · intro j
    rw [snapshotDst, off, previous.regs.temp, address, previous.write, original.2.2.2.2.2.1]
    rw [show 64#64 = BitVec.ofNat 64 64 from rfl, BitVec.add_assoc, BitVec.add_assoc,
      ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    unfold frameMem
    rw [writeWords_canWrite]
    have fit := j.isLt
    exact caller_region_write _ _ c.stackValid c.stackWrite _ 8
      (by change 64 + (32 * n + 8 * j.val) + 8 ≤ 736; omega)

theorem snapshotPrefix {base : Word} (c : Invocation base) (n : Nat) (bound : n ≤ 8) :
    CapturePrefix (pointersSet c.cpu) (snapshot (pointersSet c.cpu) n) n := by
  let s := pointersSet c.cpu
  induction n with
  | zero => exact ⟨⟨rfl,rfl,rfl,rfl,rfl,by change s.pc = s.pc + 0#64; rw [BitVec.add_zero],rfl⟩, fun _ _ => id, fun _ _ => rfl⟩
  | succ n ih =>
    let mid := snapshot s n
    have previous := ih (by omega)
    have grants := snapshotGrants c n (by omega) previous
    have step := copyStep mid n grants
    refine ⟨⟨step.1.sp.trans previous.regs.sp, step.1.input.trans previous.regs.input,
      step.1.right.trans previous.regs.right, step.1.output.trans previous.regs.output, step.1.temp.trans previous.regs.temp, ?_,
      step.1.status.trans previous.regs.status⟩, ?_, ?_⟩
    · change (runDecoded (snapshotCoordinate (source n) (sourceOffset n) (32 * n)) mid).pc = _
      rw [step.1.pc, show mid.pc = _ from previous.regs.pc, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]
      simp [Nat.mul_succ]
    · intro p w can
      change (runDecoded (snapshotCoordinate (source n) (sourceOffset n) (32 * n)) mid).mem.canRead p w = true
      rw [step.2]
      exact writeWords_canRead _ _ _ _ _ _ (previous.read _ _ can)
    · intro p w
      change (runDecoded (snapshotCoordinate (source n) (sourceOffset n) (32 * n)) mid).mem.canWrite p w = _
      rw [step.2, writeWords_canWrite, previous.write]

theorem captured_regs {base : Word} (c : Invocation base) :
    let out := captured c.cpu
    out.pc = base + 232#64 ∧ out.sp = c.cpu.sp - 672#64 ∧
      out.readReg64 .x19 = c.cpu.readReg64 .x2 ∧ out.status = .Running := by
  have pre := snapshotPrefix c 8 (by decide)
  have h := pointer_geometry c
  refine ⟨?_, pre.regs.sp.trans h.1, pre.regs.output.trans h.2.2.2.1, pre.regs.status.trans h.2.2.2.2.2.2.2⟩
  change (snapshot (pointersSet c.cpu) 8).pc = _
  rw [pre.regs.pc, h.2.2.2.2.2.2.1, BitVec.add_assoc]
  rfl

theorem captureShape (s : State) : runDecoded entryCode s = captured s := by
    unfold captured
    rw [snapshotCode]
    have tail :
        (List.range 8).flatMap (fun i => snapshotCoordinate (source i) (sourceOffset i) (32 * i)) =
          (List.range 4).flatMap (fun i => snapshotCoordinate Reg.x0 (32 * i) (32 * i)) ++
            (List.range 4).flatMap (fun i => snapshotCoordinate Reg.x1 (32 * i) (128 + 32 * i)) := by
      decide +kernel
    rw [tail]
    unfold entryCode pointersSet pointers saved
    simp only [run_append]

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
      c.cpu events (captured c.cpu) ∧ events.length = 58 ∧
      events = Crypto.HMACSHA256.ARM64.decodedEvents entryCode c.cpu := by
  have replay := captureReplay c
  have run := Crypto.ARM64.Linked.replay_linked (imageAt := fun _ : Unit => program base)
    (routine := ()) replay (checkStraightLine_permitted entry_decodes)
  exact ⟨_, run, replay.event_count.trans (by decide +kernel), rfl⟩

end Crypto.Ed25519.PointAdd.ARM64
