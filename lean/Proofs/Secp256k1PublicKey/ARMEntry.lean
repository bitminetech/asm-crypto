import Proofs.Secp256k1PublicKey.ARMInput
import Proofs.Secp256k1PublicKey.ARMLinked
import Proofs.Secp256k1PointMul.ARMEntryFrame

namespace Crypto.Secp256k1.PublicKey.ARM64

open Arm64
open Crypto.Baseline (Region)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.ARM64.Imported (runDecoded caller_region_read caller_region_write caller_outside_delta)
open Crypto.HMACSHA256 (stackRegion regionSlice stackRegion_slice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (enteredState frameMem writeWords_outside writeWords_canRead decodedEvents)
open Crypto.Poly1305.ARM64 (callerEnter callerLeave reserveLocals enter_caller run_append
  checkStraightLine checkStraightLine_permitted fragment_replay)
open Crypto.Secp256k1.PointDouble.ARM64 (move)
open Crypto.Secp256k1.PointMul.ARM64 (aligned_saves)
open Crypto.P256.PointLoad.ARM64 (Readable Writable limbs)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Kzg.FrFromDigest (digestAt digestValue)

set_option maxRecDepth 42000
set_option maxHeartbeats 1200000

def pointerCode : List Instr := [move .x19 .x0, move .x20 .x1]
def openingCode : List Instr := (callerEnter 288 ++ pointerCode) ++ loadKey

def frame (s : State) : Region := stackRegion s.sp 1312

def spills (s : State) : Region := regionSlice (frame s) 1216 96

def input (s : State) : Region := ⟨s.readReg64 .x0, 32⟩

def output (s : State) : Region := ⟨s.readReg64 .x1, 33⟩

def constants (base : BitVec 64) : Region := ⟨base + 0x1b50#64, 368⟩

def inputValue (s : State) := digestValue (digestAt s.mem (s.readReg64 .x0))

structure Entry (base : BitVec 64) (s : State) : Prop where
  pc : s.pc = base
  live : s.status = .Running
  aligned : s.spAligned = true
  inputRead : Readable s.mem (input s)
  outputWrite : Writable s.mem (output s)
  frameRead : Readable s.mem (frame s)
  frameWrite : Writable s.mem (frame s)
  table : Readable s.mem (constants base)
  frameInput : (frame s).Disjoint (input s)
  frameOutput : (frame s).Disjoint (output s)
  frameTable : (frame s).Disjoint (constants base)
  inputOutput : (input s).Disjoint (output s)
  outputTable : (output s).Disjoint (constants base)
  orderLiteral : readLimbs s.mem ((constants base).base + 104#64) = orderWords
  loaded : ∀ r, (imagesAt base r).CodeLoaded s.mem

def framed (s : State) := runDecoded (callerEnter 288) s
def pointed (s : State) := runDecoded pointerCode (framed s)
def entered (s : State) := runDecoded loadKey (pointed s)

theorem opening_bytes : span 0 16 = openingCode := by decide +kernel
theorem closing_bytes : span 74 8 = callerLeave 288 := by decide +kernel

theorem spills_base (s : State) : (spills s).base = s.sp - 96#64 := by
  unfold spills frame
  rw [stackRegion_slice _ _ _ _ (by decide)]

structure Framed (s t : State) : Prop where
  pc : t.pc = s.pc + 32#64
  stack : t.sp = s.sp - 384#64
  input : t.readReg64 .x0 = s.readReg64 .x0
  output : t.readReg64 .x1 = s.readReg64 .x1
  memory : t.mem = frameMem s 96#64
  live : t.status = s.status

theorem entry_spill_grant {base : BitVec 64} {s : State} (c : Entry base s) (i : Fin 12) :
    s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  have within : 1216 + 8 * i.val + 8 ≤ (frame s).bytes := by
    change 1216 + 8 * i.val + 8 ≤ 1312
    have := i.isLt
    omega
  have permission := caller_region_write _ _ c.frameWrite.valid c.frameWrite.write _ _ within
  have spillsAddress : (frame s).base + 1216#64 = s.sp - 96#64 := spills_base s
  rw [BitVec.ofNat_add, ← BitVec.add_assoc] at permission
  change s.mem.canWrite ((frame s).base + 1216#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true at permission
  rwa [spillsAddress] at permission

theorem framed_effect {base : BitVec 64} {s : State} (c : Entry base s) : Framed s (framed s) := by
  unfold framed
  rw [enter_caller _ _ c.aligned (aligned_saves c.aligned) (entry_spill_grant c)]
  constructor
  · simp [reserveLocals, enteredState, State.advancePC, State.setPC, BitVec.add_assoc]
  · change s.sp - 96#64 - 288#64 = _
    bv_omega
  · rfl
  · rfl
  · rfl
  · rfl

structure FixedPointers (s t : State) : Prop where
  pc : t.pc = s.pc + 8#64
  input : t.readReg64 .x19 = s.readReg64 .x0
  output : t.readReg64 .x20 = s.readReg64 .x1
  stack : t.sp = s.sp
  memory : t.mem = s.mem
  live : t.status = s.status

theorem pointer_effect (s : State) : FixedPointers s (runDecoded pointerCode s) := by
  constructor <;> simp (config := {decide := true}) [pointerCode, move, runDecoded, execInstWithSvc,
    evalLogical, shiftVal, shift64, State.readReg, State.writeReg, State.readReg64, State.writeReg64,
    State.advancePC, RegFile.read, RegFile.write, Reg.x0, Reg.x1, Reg.x19, Reg.x20, Reg.xzr, BitVec.add_assoc]

theorem framed_outside {base : BitVec 64} {s : State} (c : Entry base s) (p : BitVec 64)
    (outside : ¬(frame s).Contains p) : (framed s).mem.cells p = s.mem.cells p := by
  have fit : 1216 + 96 ≤ (frame s).bytes := by change 1312 ≤ 1312; decide
  have span := regionSlice_valid (frame s) 1216 96 c.frameRead.valid fit
  have away := caller_outside_delta _ span p (fun h => outside
    (regionSlice_inside _ _ _ c.frameRead.valid fit p h))
  rw [show (regionSlice (frame s) 1216 96).base = s.sp - 96#64 from spills_base s] at away
  rw [(framed_effect c).memory, frameMem]
  exact writeWords_outside _ _ _ 12 p away

structure Entered (base : BitVec 64) (s t : State) : Prop where
  pc : t.pc = base + 64#64
  input : t.readReg64 .x19 = s.readReg64 .x0
  output : t.readReg64 .x20 = s.readReg64 .x1
  stack : t.sp = s.sp - 384#64
  memory : t.mem = (framed s).mem
  live : t.status = .Running
  value : (limbs t).value = inputValue s

attribute [local irreducible] runDecoded

private theorem original_key {base : BitVec 64} {s : State} (c : Entry base s) :
    digestValue (digestAt (framed s).mem (s.readReg64 .x0)) = inputValue s := by
  unfold inputValue digestValue digestAt
  change EthLib.Base.ByteOrder.ofBE (AES128GHASH.RV64.octets (framed s).mem (s.readReg64 .x0) 32) =
    EthLib.Base.ByteOrder.ofBE (AES128GHASH.RV64.octets s.mem (s.readReg64 .x0) 32)
  apply congrArg EthLib.Base.ByteOrder.ofBE
  unfold AES128GHASH.RV64.octets
  apply List.map_congr_left
  intro i hi
  have h := Crypto.ARM64.Imported.caller_region_contains_offset (input s) c.inputRead.valid i (List.mem_range.mp hi)
  have held := framed_outside c _ (fun hit => c.frameInput _ ⟨hit, h⟩)
  exact congrArg UInt8.ofBitVec (Crypto.ARM64.Imported.read8_of_cell _ held)


private structure KeyStage (s t : State) : Prop where
  pc : t.pc = s.pc + 24#64
  input : t.readReg64 .x19 = s.readReg64 .x19
  output : t.readReg64 .x20 = s.readReg64 .x20
  stack : t.sp = s.sp
  memory : t.mem = s.mem
  live : t.status = s.status
  value : (limbs t).value = digestValue (digestAt s.mem (s.readReg64 .x19))

private theorem load_stage (s : State) (reads : Reads s.mem (s.readReg64 .x19)) :
    KeyStage s (runDecoded loadKey s) := by
  have parsed := loaded_key_value s reads
  have same := load_key s reads
  rw [same]
  refine ⟨rfl, ?_, ?_, rfl, rfl, rfl, ?_⟩
  · simp (config := {decide := true}) [keyLoaded, State.readReg64, State.writeReg64, State.setPC, RegFile.read, RegFile.write]
  · simp (config := {decide := true}) [keyLoaded, State.readReg64, State.writeReg64, State.setPC, RegFile.read, RegFile.write]
  · exact (congrArg (fun q => (limbs q).value) same).symm.trans parsed

private theorem pointer_reads {base : BitVec 64} {s f p : State}
    (c : Entry base s) (saved : Framed s f) (moves : FixedPointers f p) : Reads p.mem (p.readReg64 .x19) := by
  intro i
  rw [moves.input, saved.input, moves.memory, saved.memory, frameMem]
  apply writeWords_canRead
  exact caller_region_read _ _ c.inputRead.valid c.inputRead.read _ _ (by
    change 8 * i.val + 8 ≤ 32
    have := i.isLt
    omega)

theorem enter_native {base : BitVec 64} {s : State} (c : Entry base s) : Entered base s (entered s) := by
  have save : Framed s (framed s) := framed_effect c
  have p : FixedPointers (framed s) (pointed s) := pointer_effect (framed s)
  have theKey : KeyStage (pointed s) (entered s) := load_stage (pointed s) (pointer_reads c save p)
  refine ⟨?_, theKey.input.trans (p.input.trans save.input), theKey.output.trans (p.output.trans save.output),
    theKey.stack.trans (p.stack.trans save.stack), theKey.memory.trans p.memory,
    theKey.live.trans (p.live.trans (save.live.trans c.live)), ?_⟩
  · rw [theKey.pc, p.pc, save.pc, c.pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  · rw [theKey.value, p.memory, p.input, save.input]
    exact original_key c

theorem entry_replay {base : BitVec 64} {s : State} (c : Entry base s) :
    LinkedExecution (imagesAt base) s (decodedEvents openingCode s) (entered s) := by
  have checked : checkStraightLine (Crypto.Poly1305.ARM64.routineImage PublicKeyImage.ARM64.instructions) 0 openingCode = true := by decide +kernel
  have shape : runDecoded openingCode s = entered s := by
    simp only [openingCode, run_append, entered, pointed, framed]
  have complete : (runDecoded openingCode s).status = .Running := by rw [shape]; exact (enter_native c).live
  have start : s.pc = base + BitVec.ofNat 64 0 := by simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using c.pc
  obtain ⟨events, ran⟩ := fragment_replay checked start (c.loaded .main) complete
  rw [← shape, ← ran.decoded_events]
  exact replay_linked (imageAt := imagesAt base) (routine := .main) ran (checkStraightLine_permitted checked)

end Crypto.Secp256k1.PublicKey.ARM64
