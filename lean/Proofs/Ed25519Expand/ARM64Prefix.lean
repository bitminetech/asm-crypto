import Proofs.Ed25519Expand.ARM64Images
import Proofs.Ed25519Expand.ARM64SeedCopy
import Proofs.Ed25519PublicKey.ARM64LinkedCore
import Proofs.HMACSHA256.EncodedByteList

namespace Crypto.Ed25519.Expand.ARM64

open Crypto.Ed25519.PublicKey.ARM64
open Crypto.Reference.SHA512Block (Word)
open Crypto.ARM64.Imported (runDecoded address_delta instructionObservation loaded_fetch_of_fetch addWithCarry64_add)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine checkStraightLine_permitted fragment_replay localInstruction
  run_append enter_caller reserveLocals)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords writeWords_word writeWords_outside)
open Crypto.AES128CTR.ARM64 (decoded_register_frame)

theorem copyAsWords (s : Arm64.State) (source dest : Word) :
    copiedCoordinate s source dest =
      writeWords s.mem dest (fun j => s.mem.read64 (source + BitVec.ofNat 64 (8 * j))) 4 := by
  simp [copiedCoordinate, writeWords]

theorem copiedCoordinate_byte (s : Arm64.State) (source dest : Word) (i : Fin 32) :
    (copiedCoordinate s source dest).read8 (dest + BitVec.ofNat 64 i.val) =
      s.mem.read8 (source + BitVec.ofNat 64 i.val) := by
  let lane := i.val / 8
  let inner : Fin 8 := ⟨i.val % 8, Nat.mod_lt _ (by decide)⟩
  have index : i.val = 8 * lane + inner.val := by
    unfold lane inner
    exact (Nat.div_add_mod _ _).symm
  have byteAt (p : Word) : p + BitVec.ofNat 64 i.val =
      p + BitVec.ofNat 64 (8 * lane) + BitVec.ofNat 64 inner.val := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← index]
  have word : (copiedCoordinate s source dest).read64 (dest + BitVec.ofNat 64 (8 * lane)) =
      s.mem.read64 (source + BitVec.ofNat 64 (8 * lane)) := by
    rw [copyAsWords]
    exact writeWords_word _ _ _ 4 lane (by unfold lane; have := i.isLt; omega) (by decide)
  rw [byteAt dest, byteAt source,
    ← Crypto.HMACSHA256.ARM64.read64_byte (copiedCoordinate s source dest) (dest + BitVec.ofNat 64 (8 * lane)) inner,
    ← Crypto.HMACSHA256.ARM64.read64_byte s.mem (source + BitVec.ofNat 64 (8 * lane)) inner, word]

structure SnapshotFrameGrant (s : Arm64.State) : Prop where
  aligned : s.spAligned = true
  frameAligned : (s.sp - 96#64) &&& 15#64 = 0#64
  write : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true

def expandSaved (s : Arm64.State) := runDecoded expandSave s
def expandHeader (s : Arm64.State) := runDecoded expandDescriptorHeader (expandSaved s)
def expandPayload (s : Arm64.State) := runDecoded expandDescriptorPayload (expandHeader s)
def expandCallSite (s : Arm64.State) := runDecoded expandHashArgs (expandPayload s)
def expandSHAEntry (windows : LinkProfile) (s : Arm64.State) := runDecoded [expandCall windows] (expandCallSite s)
def ExpandPath (windows : LinkProfile) (base : Word) (s out : Arm64.State) : Prop :=
  ∃ code events, Replay (expandProgram windows base) s code events out ∧ code.all localInstruction = true

theorem ExpandPath.fragment {windows : LinkProfile} {base : Word} {s : Arm64.State} {off : Nat} {code : List Arm64.Instr}
    (checked : checkStraightLine (expandProgram windows) off code = true)
    (pc : s.pc = base + BitVec.ofNat 64 off) (loaded : (expandProgram windows base).CodeLoaded s.mem)
    (done : (runDecoded code s).status = .Running) : ExpandPath windows base s (runDecoded code s) := by
  obtain ⟨events, replay⟩ := fragment_replay checked pc loaded done
  exact ⟨code, events, replay, checkStraightLine_permitted checked⟩

theorem ExpandPath.trans {windows : LinkProfile} {base : Word} {s mid out : Arm64.State}
    (before : ExpandPath windows base s mid) (after : ExpandPath windows base mid out) :
    ExpandPath windows base s out := by
  obtain ⟨a, ae, ar, okA⟩ := before
  obtain ⟨b, be, br, okB⟩ := after
  exact ⟨a ++ b, ae ++ be, ar.append br, by simp [okA, okB]⟩

theorem ExpandPath.keepCode {windows : LinkProfile} {base : Word} {s out : Arm64.State}
    (path : ExpandPath windows base s out) (code : (expandProgram windows base).CodeLoaded s.mem) :
    (expandProgram windows base).CodeLoaded out.mem := by
  obtain ⟨_, _, replay, allowed⟩ := path
  exact replay.keeps_code allowed code

theorem ExpandPath.linked {windows base s out} (native : ExpandPath windows base s out) : LinkedPath s out := by
  obtain ⟨code, events, replay, forms⟩ := native
  apply LinkedPath.from replay
  apply List.all_eq_true.mpr
  intro i hit
  simp only [linkedInstruction, List.all_eq_true.mp forms i hit, Bool.true_or]

structure SHACallView (windows : LinkProfile) (base : Word) (s out : Arm64.State) : Prop where
  target : out.pc = base + expandHashOffset windows
  link : out.readReg64 .lr = base + 96#64
  memory : out.mem = s.mem
  live : out.status = s.status

theorem expandCall_effect (windows : LinkProfile) (base : Word) (s : Arm64.State)
    (pc : s.pc = base + 92#64) : SHACallView windows base s (runDecoded [expandCall windows] s) := by
  cases windows <;> constructor <;>
    simp (config := {decide := true}) [expandCall, expandHashOffset, runDecoded, Arm64.execInstWithSvc,
      Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.State.setPC, Arm64.RegFile.read,
      Arm64.RegFile.write, pc, BitVec.add_assoc, BitVec.sub_eq_add_neg]

theorem expandCall_replays (windows : LinkProfile) (base : Word) (s : Arm64.State)
    (pc : s.pc = base + 92#64) (loaded : (expandProgram windows base).CodeLoaded s.mem)
    (live : s.status = .Running) :
    Replay (expandProgram windows base) s [expandCall windows] [instructionObservation (expandCall windows) s]
      (runDecoded [expandCall windows] s) ∧ SHACallView windows base s (runDecoded [expandCall windows] s) := by
  have off : (s.pc - base).toNat = 92 := by rw [pc, address_delta]; rfl
  have fetch : (expandProgram windows base).fetch s.pc = some (expandCall windows) := by
    change ((expandProgram windows base).readWordOff (s.pc - base).toNat).bind Arm64.decode = _
    rw [off]
    exact (expand_decodes windows).2.2.2.2.1
  have view := expandCall_effect windows base s pc
  exact ⟨.step live fetch (loaded_fetch_of_fetch loaded fetch) (.nil _ (view.live.trans live)), view⟩

def headerWord (i : Nat) : Word := if i = 0 then 56 else if i = 1 then 24 else 32

structure ExpandHeaderGrant (s : Arm64.State) : Prop where
  aligned : s.spAligned = true
  write : ∀ i : Fin 3, s.mem.canWrite (s.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem expandHeader_effect (s : Arm64.State) (grant : ExpandHeaderGrant s) :
    let out := runDecoded expandDescriptorHeader s
    out.sp = s.sp ∧ out.readReg64 .x0 = s.readReg64 .x0 ∧ out.mem = writeWords s.mem s.sp headerWord 3 := by
  have aligned := grant.aligned
  unfold Arm64.State.spAligned at aligned
  have a : s.mem.canWrite s.sp 8 = true := by simpa using grant.write 0
  have b : s.mem.canWrite (s.sp + 8#64) 8 = true := grant.write 1
  have c : s.mem.canWrite (s.sp + 16#64) 8 = true := grant.write 2
  constructor <;> simp (config := {decide := true}) [expandDescriptorHeader, runDecoded,
    Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64,
    Arm64.execMoveWide, Arm64.execStp, Arm64.execStr, Arm64.evalAddrMode, Arm64.State.spAligned,
    Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.State.readReg,
    Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC,
    Arm64.State.setMem, Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Memory.writeSized,
    writeWords, headerWord, aligned, a, b, c]

def expandPayloadEntry (s : Arm64.State) : Arm64.State :=
  runDecoded [.addSubImm .W64 .ADD .x15 .sp 0#12 false] (expandHeader s)

theorem expandPayloadEntry_effect (s : Arm64.State) :
    let before := expandHeader s
    let out := expandPayloadEntry s
    out.sp = before.sp ∧ out.readReg64 .x15 = before.sp ∧ out.readReg64 .x0 = before.readReg64 .x0 ∧ out.mem = before.mem := by
  unfold expandPayloadEntry
  have any (before : Arm64.State) :
      let out := runDecoded [.addSubImm .W64 .ADD .x15 .sp 0#12 false] before
      out.sp = before.sp ∧ out.readReg64 .x15 = before.sp ∧ out.readReg64 .x0 = before.readReg64 .x0 ∧ out.mem = before.mem := by
    simp (config := {decide := true}) [runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubImm,
      Arm64.evalAddSub, addWithCarry64_add, Arm64.State.readReg64, Arm64.State.readReg,
      Arm64.State.writeReg64, Arm64.State.writeReg, Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write]
  exact any (expandHeader s)

theorem expandPayload_shape (s : Arm64.State) :
    expandPayload s = runDecoded (snapshotCoordinate .x0 0 24) (expandPayloadEntry s) := by
  unfold expandPayload expandPayloadEntry
  have code : expandDescriptorPayload = [.addSubImm .W64 .ADD .x15 .sp 0#12 false] ++ snapshotCoordinate .x0 0 24 := rfl
  rw [code, run_append]

theorem expandPayload_stack (s : Arm64.State) (grant : CoordinateSnapshotGrant (expandPayloadEntry s) .x0 0 24) :
    (expandPayload s).sp = (expandPayloadEntry s).sp := by
  rw [expandPayload_shape]
  exact (snapshotCoordinate_effect (expandPayloadEntry s) 0 24 grant).stack

theorem expandArgumentMemory (windows : LinkProfile) (s : Arm64.State) :
    (expandSHAEntry windows s).mem = (expandPayload s).mem := by
  have args (t : Arm64.State) : (runDecoded expandHashArgs t).mem = t.mem := rfl
  have link (t : Arm64.State) : (runDecoded [expandCall windows] t).mem = t.mem := by cases windows <;> rfl
  exact (link (expandCallSite s)).trans (args (expandPayload s))

theorem expandArgumentDescriptor (windows : LinkProfile) (s : Arm64.State) :
    (expandSHAEntry windows s).readReg64 .x0 = (expandPayload s).sp := by
  have args (cpu : Arm64.State) : (runDecoded expandHashArgs cpu).readReg64 .x0 = cpu.sp := by
    simp (config := {decide := true}) [expandHashArgs, runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubImm,
      Arm64.evalAddSub, addWithCarry64_add, Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64,
      Arm64.State.readReg64, Arm64.State.readReg, Arm64.State.writeReg64, Arm64.State.writeReg,
      Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write]
  have link (t : Arm64.State) : (runDecoded [expandCall windows] t).readReg64 .x0 = t.readReg64 .x0 := by
    cases windows <;> rfl
  exact (link (expandCallSite s)).trans (args (expandPayload s))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem expandDescriptorPayload_read (windows : LinkProfile) (s : Arm64.State)
    (grant : CoordinateSnapshotGrant (expandPayloadEntry s) .x0 0 24) (i : Fin 32) :
    let out := expandSHAEntry windows s
    let before := expandPayloadEntry s
    out.mem.read8 (out.readReg64 .x0 + 24#64 + BitVec.ofNat 64 i.val) =
      before.mem.read8 (before.readReg64 .x0 + BitVec.ofNat 64 i.val) := by
  let before := expandPayloadEntry s
  have actual := snapshotCoordinate_effect before 0 24 grant
  have state := expandPayload_shape s
  have dest : snapshotDst before 24 = (expandPayload s).sp + 24#64 := by
    rw [snapshotDst, state, actual.stack]
    have setup := expandPayloadEntry_effect s
    rw [show before.readReg64 .x15 = _ from setup.2.1, show before.sp = _ from setup.1]
    rfl
  have src : snapshotSrc before .x0 0 = before.readReg64 .x0 := by
    unfold snapshotSrc
    rw [show (BitVec.ofNat 12 0).zeroExtend 64 = 0#64 from rfl, BitVec.add_zero]
  dsimp only
  rw [expandArgumentDescriptor, expandArgumentMemory, ← dest,
    show (expandPayload s).mem = _ from (congrArg Arm64.State.mem state).trans actual.memory, src]
  exact copiedCoordinate_byte before _ _ i

theorem expandArgumentStack (windows : LinkProfile) (s : Arm64.State) :
    (expandSHAEntry windows s).sp = (expandPayload s).sp := by
  have args (t : Arm64.State) : (runDecoded expandHashArgs t).sp = t.sp := rfl
  have link (t : Arm64.State) : (runDecoded [expandCall windows] t).sp = t.sp := by cases windows <;> rfl
  exact (link (expandCallSite s)).trans (args (expandPayload s))

theorem shifted_delta (p a b : Word) : p + a - (p + b) = a - b := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
  calc
    _ = (p + -p) + (a + -b) := by ac_rfl
    _ = _ := by rw [BitVec.add_neg_eq_sub, BitVec.sub_self, BitVec.zero_add]

private theorem headerReadAfterPayload (s : Arm64.State)
    (grant : CoordinateSnapshotGrant (expandPayloadEntry s) .x0 0 24) (word : Fin 3) :
    (expandPayload s).mem.read64 ((expandPayloadEntry s).sp + BitVec.ofNat 64 (8 * word.val)) =
      (expandPayloadEntry s).mem.read64 ((expandPayloadEntry s).sp + BitVec.ofNat 64 (8 * word.val)) := by
  let initial := expandPayloadEntry s
  have pre := expandPayloadEntry_effect s
  have actual := snapshotCoordinate_effect initial 0 24 grant
  have dest : snapshotDst initial 24 = initial.sp + 24#64 := by
    rw [snapshotDst, show initial.readReg64 .x15 = _ from pre.2.1, ← show initial.sp = _ from pre.1]
    rfl
  apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
  intro j
  rw [expandPayload_shape, actual.memory, copyAsWords]
  apply Crypto.HMACSHA256.ARM64.writeWords_outside
  rw [dest, BitVec.add_assoc, ← BitVec.ofNat_add, shifted_delta, BitVec.toNat_sub]
  have fit : (BitVec.ofNat 64 (8 * word.val + j.val)).toNat = 8 * word.val + j.val :=
    Nat.mod_eq_of_lt (by have := j.isLt; have := word.isLt; omega)
  rw [fit]
  change 32 ≤ (2^64 - 24 + (8 * word.val + j.val)) % 2^64
  rw [Nat.mod_eq_of_lt (by have := j.isLt; have := word.isLt; omega)]
  omega

set_option maxRecDepth 8192 in
private theorem expandDescriptorWord (windows : LinkProfile) (s : Arm64.State) (head : ExpandHeaderGrant (expandSaved s))
    (payload : CoordinateSnapshotGrant (expandPayloadEntry s) .x0 0 24) (word : Fin 3) :
    (expandSHAEntry windows s).mem.read64 ((expandSHAEntry windows s).readReg64 .x0 + BitVec.ofNat 64 (8 * word.val)) =
      headerWord word.val := by
  let before := expandPayloadEntry s
  have prep := expandPayloadEntry_effect s
  have header := expandHeader_effect (expandSaved s) head
  have beforeSP : before.sp = (expandSaved s).sp := prep.1.trans header.1
  have beforeMem : before.mem = writeWords (expandSaved s).mem (expandSaved s).sp headerWord 3 := prep.2.2.2.trans header.2.2
  rw [expandArgumentMemory, expandArgumentDescriptor, expandPayload_stack s payload, headerReadAfterPayload s payload word,
    show (expandPayloadEntry s).mem = _ from beforeMem, show (expandPayloadEntry s).sp = _ from beforeSP]
  exact writeWords_word _ _ _ 3 word.val word.isLt (by decide)

theorem expandDescriptorOffset (windows : LinkProfile) (s : Arm64.State) (head : ExpandHeaderGrant (expandSaved s))
    (payload : CoordinateSnapshotGrant (expandPayloadEntry s) .x0 0 24) :
    (expandSHAEntry windows s).mem.read64 ((expandSHAEntry windows s).readReg64 .x0 + 8#64) = 24#64 :=
  expandDescriptorWord windows s head payload ⟨1, by decide⟩

theorem expandDescriptorLength (windows : LinkProfile) (s : Arm64.State) (head : ExpandHeaderGrant (expandSaved s))
    (payload : CoordinateSnapshotGrant (expandPayloadEntry s) .x0 0 24) :
    (expandSHAEntry windows s).mem.read64 ((expandSHAEntry windows s).readReg64 .x0 + 16#64) = 32#64 :=
  expandDescriptorWord windows s head payload ⟨2, by decide⟩

private def keepDestination (r : Nat) := r == 19

private theorem headerDestination (s : Arm64.State) :
    (runDecoded expandDescriptorHeader s).readReg64 .x19 = s.readReg64 .x1 := by
  let copy : List Arm64.Instr := [.logicalShift .W64 .ORR .x19 .xzr .x1 .LSL 0]
  let rest := expandDescriptorHeader.drop 1
  have shape : expandDescriptorHeader = copy ++ rest := rfl
  have move (cpu : Arm64.State) : (runDecoded copy cpu).readReg64 .x19 = cpu.readReg64 .x1 := by
    simp (config := {decide := true}) [copy, runDecoded, Arm64.execInstWithSvc, Arm64.execLogicalShift,
      Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg64, Arm64.State.readReg,
      Arm64.State.writeReg64, Arm64.State.writeReg, Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write]
  have keep := (decoded_register_frame keepDestination rest (runDecoded copy s) (by decide +kernel)).regs 19 (by decide)
  rw [shape, run_append]
  exact keep.trans (move s)

private theorem hashCall_destination (s : Arm64.State) :
    let entry := runDecoded expandHashArgs s
    entry.readReg64 .x1 = s.readReg64 .x19 ∧ entry.readReg64 .x19 = s.readReg64 .x19 := by
  simp (config := {decide := true}) [expandHashArgs, runDecoded, Arm64.execInstWithSvc, Arm64.execLogicalShift,
    Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, Arm64.execAddSubImm, Arm64.evalAddSub,
    Arm64.State.readReg64, Arm64.State.readReg, Arm64.State.writeReg64, Arm64.State.writeReg,
    Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write]

set_option maxRecDepth 8192 in
theorem expandSHAEntry_destination (windows : LinkProfile) (s : Arm64.State) :
    (expandSHAEntry windows s).readReg64 .x1 = s.readReg64 .x1 ∧
      (expandSHAEntry windows s).readReg64 .x19 = s.readReg64 .x1 := by
  have kept : (expandSaved s).readReg64 .x1 = s.readReg64 .x1 :=
    (decoded_register_frame (· == 1) expandSave s (by decide +kernel )).regs 1 (by decide)
  have header := (headerDestination (expandSaved s)).trans kept
  have payload : (expandPayload s).readReg64 .x19 = (expandHeader s).readReg64 .x19 :=
    (decoded_register_frame keepDestination expandDescriptorPayload (expandHeader s) (by decide +kernel)).regs 19 (by decide)
  have called := hashCall_destination (expandPayload s)
  have link (t : Arm64.State) :
      (runDecoded [expandCall windows] t).readReg64 .x1 = t.readReg64 .x1 ∧
        (runDecoded [expandCall windows] t).readReg64 .x19 = t.readReg64 .x19 := by
    cases windows <;> exact ⟨rfl,rfl⟩
  have branch := link (expandCallSite s)
  exact ⟨branch.1.trans (called.1.trans (payload.trans header)),
    branch.2.trans (called.2.trans (payload.trans header))⟩

theorem expandSaved_sp (s : Arm64.State) (frame : SnapshotFrameGrant s) :
    (expandSaved s).sp = s.sp - 160#64 := by
  unfold expandSaved expandSave
  rw [enter_caller s 64#12 frame.aligned frame.frameAligned frame.write]
  change s.sp - 96#64 - 64#64 = _
  rw [BitVec.sub_sub]
  rfl

private theorem expandSave_control (s : Arm64.State) (aligned : s.spAligned = true)
    (bottom : (s.sp - 96#64) &&& 15#64 = 0#64)
    (write : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    (expandSaved s).pc = s.pc + 32#64 ∧ (expandSaved s).status = s.status := by
  unfold expandSaved expandSave
  rw [enter_caller s 64#12 aligned bottom write]
  constructor
  · change s.pc + 28#64 + 4#64 = s.pc + 32#64
    rw [BitVec.add_assoc]
    rfl
  · rfl

private theorem expandHeader_control (s : Arm64.State) (grant : ExpandHeaderGrant s) :
    let out := runDecoded expandDescriptorHeader s
    out.pc = s.pc + 24#64 ∧ out.status = s.status := by
  have aligned := grant.aligned
  unfold Arm64.State.spAligned at aligned
  have a : s.mem.canWrite s.sp 8 = true := by simpa using grant.write 0
  have b : s.mem.canWrite (s.sp + 8#64) 8 = true := grant.write 1
  have c : s.mem.canWrite (s.sp + 16#64) 8 = true := grant.write 2
  constructor <;> simp (config := {decide := true}) [expandDescriptorHeader, runDecoded,
    Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64,
    Arm64.execMoveWide, Arm64.execStp, Arm64.execStr, Arm64.evalAddrMode, Arm64.State.spAligned,
    Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.State.readReg,
    Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC,
    Arm64.State.setPC, Arm64.State.setMem, Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Memory.writeSized,
    aligned, a, b, c, BitVec.add_assoc]

theorem expand_linkedSaveFromCaller {windows : LinkProfile} {base : Word} {s : Arm64.State}
    (pc : s.pc = base) (running : s.status = .Running) (code : (expandProgram windows base).CodeLoaded s.mem)
    (aligned : s.spAligned = true) (bottom : (s.sp - 96#64) &&& 15#64 = 0#64)
    (write : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    ExpandPath windows base s (expandSaved s) ∧
      (expandSaved s).pc = base + 32#64 ∧ (expandSaved s).status = .Running := by
  have cursor := expandSave_control s aligned bottom write
  have live := cursor.2.trans running
  have target := cursor.1.trans (congrArg (· + 32#64) pc)
  exact ⟨ExpandPath.fragment (expand_decodes windows).1 (by simpa using pc) code live, target, live⟩

theorem expand_linkedHeaderFromCaller {windows : LinkProfile} {base : Word} {s : Arm64.State}
    (pc : (expandSaved s).pc = base + 32#64) (running : (expandSaved s).status = .Running)
    (code : (expandProgram windows base).CodeLoaded (expandSaved s).mem)
    (grant : ExpandHeaderGrant (expandSaved s)) :
    ExpandPath windows base (expandSaved s) (expandHeader s) ∧
      (expandHeader s).pc = base + 56#64 ∧ (expandHeader s).status = .Running := by
  have cursor : (expandHeader s).pc = (expandSaved s).pc + 24#64 ∧
      (expandHeader s).status = (expandSaved s).status := expandHeader_control (expandSaved s) grant
  have live := cursor.2.trans running
  have target : (expandHeader s).pc = base + 56#64 := by
    rw [cursor.1, pc, BitVec.add_assoc]
    rfl
  exact ⟨ExpandPath.fragment (expand_decodes windows).2.1 pc code live, target, live⟩

structure ExpandPrefixResult (windows : LinkProfile) (base : Word) (s : Arm64.State) : Prop where
  savedPC : (expandSaved s).pc = base + 32#64
  savedLive : (expandSaved s).status = .Running
  headerPC : (expandHeader s).pc = base + 56#64
  headerLive : (expandHeader s).status = .Running
  payloadPC : (expandPayload s).pc = base + 84#64
  payloadLive : (expandPayload s).status = .Running
  sitePC : (expandCallSite s).pc = base + 92#64
  siteLive : (expandCallSite s).status = .Running
  path : LinkedPath s (expandSHAEntry windows s)
  entry : (expandSHAEntry windows s).pc = base + expandHashOffset windows
  running : (expandSHAEntry windows s).status = .Running
  descriptor : (expandSHAEntry windows s).readReg64 .x0 = (expandSHAEntry windows s).sp
  stack : (expandSHAEntry windows s).sp = s.sp - 160#64
  destination : (expandSHAEntry windows s).readReg64 .x1 = s.readReg64 .x1
  offset : (expandSHAEntry windows s).mem.read64 ((expandSHAEntry windows s).sp + 8#64) = 24#64

private theorem payloadAddress_control (s : Arm64.State) :
    let out := runDecoded [.addSubImm .W64 .ADD .x15 .sp 0#12 false] s
    out.pc = s.pc + 4#64 ∧ out.status = s.status := ⟨rfl, rfl⟩

private theorem payloadStart_control (s : Arm64.State) :
    (expandPayloadEntry s).pc = (expandHeader s).pc + 4#64 ∧
    (expandPayloadEntry s).status = (expandHeader s).status :=
  payloadAddress_control (expandHeader s)

private theorem expandArgs_control (s : Arm64.State) :
    (runDecoded expandHashArgs s).pc = s.pc + 8#64 ∧ (runDecoded expandHashArgs s).status = s.status := by
  constructor
  · change s.pc + 4#64 + 4#64 = _
    rw [BitVec.add_assoc]
    rfl
  · rfl

set_option maxRecDepth 8192 in
theorem expand_prefixFromEntry {windows : LinkProfile} {base : Word} {s : Arm64.State}
    (frame : SnapshotFrameGrant s) (header : ExpandHeaderGrant (expandSaved s))
    (payload : CoordinateSnapshotGrant (expandPayloadEntry s) .x0 0 24)
    (pc : s.pc = base) (live : s.status = .Running) (loaded : (expandProgram windows base).CodeLoaded s.mem) :
    ExpandPrefixResult windows base s := by
  obtain ⟨saved, savedPC, savedLive⟩ :=
    expand_linkedSaveFromCaller pc live loaded frame.aligned frame.frameAligned frame.write
  obtain ⟨headed, headPC, headLive⟩ :=
    expand_linkedHeaderFromCaller savedPC savedLive (saved.keepCode loaded) header
  have textHeader := headed.keepCode (saved.keepCode loaded)
  have native := snapshotCoordinate_effect (expandPayloadEntry s) 0 24 payload
  have psLive : (expandPayload s).status = .Running := by
    rw [expandPayload_shape]
    exact native.status.trans ((payloadStart_control s).2.trans headLive)
  have psPC : (expandPayload s).pc = base + 84#64 := by
    rw [expandPayload_shape, native.pc, (payloadStart_control s).1, headPC, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have copied : ExpandPath windows base (expandHeader s) (expandPayload s) :=
    ExpandPath.fragment (expand_decodes windows).2.2.1 headPC textHeader psLive
  have view := expandArgs_control (expandPayload s)
  have sitePC : (expandCallSite s).pc = base + 92#64 := by
    rw [show (expandCallSite s).pc = _ from view.1, psPC, BitVec.add_assoc]
    rfl
  have siteLive : (expandCallSite s).status = .Running := view.2.trans psLive
  have args : ExpandPath windows base (expandPayload s) (expandCallSite s) :=
    ExpandPath.fragment (expand_decodes windows).2.2.2.1 psPC (copied.keepCode textHeader) siteLive
  obtain ⟨branch, call⟩ := expandCall_replays windows base (expandCallSite s) sitePC
    (args.keepCode (copied.keepCode textHeader)) siteLive
  have forms : [expandCall windows].all linkedInstruction = true := by cases windows <;> decide +kernel
  have path := ((saved.trans headed).trans copied).trans args
  have desc := (expandArgumentDescriptor windows s).trans (expandArgumentStack windows s).symm
  have stack := (expandArgumentStack windows s).trans ((expandPayload_stack s payload).trans
    ((expandPayloadEntry_effect s).1.trans ((expandHeader_effect (expandSaved s) header).1.trans (expandSaved_sp s frame))))
  have offset := expandDescriptorOffset windows s header payload
  rw [desc] at offset
  exact ⟨savedPC, savedLive, headPC, headLive, psPC, psLive, sitePC, siteLive, path.linked.trans (LinkedPath.from branch forms), call.target, call.live.trans siteLive, desc, stack,
    (expandSHAEntry_destination windows s).1, offset⟩


def seedDescriptor (seed : Vector UInt8 32) : Crypto.Reference.ByteList :=
  ⟨56, 24, ⟨seed.toArray⟩⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
theorem actualSeedDescriptor (windows : LinkProfile) (s : Arm64.State) (seed : Vector UInt8 32)
    (header : ExpandHeaderGrant (expandSaved s))
    (payload : CoordinateSnapshotGrant (expandPayloadEntry s) .x0 0 24)
    (loaded : ∀ i : Fin 32, (expandPayloadEntry s).mem.read8
      ((expandPayloadEntry s).readReg64 .x0 + BitVec.ofNat 64 i.val) = seed[i.val].toBitVec) :
    let atSha := expandSHAEntry windows s
    Crypto.HMACSHA256.EncodedByteList atSha.mem (atSha.readReg64 .x0) (seedDescriptor seed) := by
  let atSha := expandSHAEntry windows s
  have headerSize := expandDescriptorWord windows s header payload ⟨0, by decide⟩
  have source (i : Fin 32) := (expandDescriptorPayload_read windows s payload i).trans (loaded i)
  have count : (seedDescriptor seed).bytes.size = 32 := by
    unfold seedDescriptor ByteArray.size
    exact Vector.size_toArray _
  refine ⟨by simpa [headerWord, seedDescriptor] using headerSize, expandDescriptorOffset windows s header payload,
    (expandDescriptorLength windows s header payload).trans (congrArg (BitVec.ofNat 64) count).symm, ?_⟩
  intro j
  let i : Fin 32 := ⟨j.val, by
    have fits := j.isLt
    simpa only [seedDescriptor, ByteArray.size, Vector.size_toArray] using fits⟩
  have address : atSha.readReg64 .x0 + BitVec.ofNat 64 (24 + j.val) =
      atSha.readReg64 .x0 + 24#64 + BitVec.ofNat 64 i.val := by rw [BitVec.ofNat_add, BitVec.add_assoc]
  have got := (congrArg atSha.mem.read8 address).trans (source i)
  have value : (seedDescriptor seed).bytes[j.val]!.toBitVec = seed[i.val].toBitVec := by
    rw [getElem!_pos (seedDescriptor seed).bytes j.val j.isLt]
    change (seed.toArray[j.val]).toBitVec = seed[i.val].toBitVec
    rw [Vector.getElem_toArray]
  exact got.trans value.symm

end Crypto.Ed25519.Expand.ARM64
