import Proofs.Secp256k1LiftX.ARMNative
import Proofs.Secp256k1PointAdd.ARMFinishInvoke
import Proofs.Secp256k1ECDH.Agreement
import Proofs.P256PointLoad.ARMAmbient
import Proofs.P256PointLoad.ARMOrdinary
import Proofs.P256PointLoad.ARMPaired
import Proofs.Secp256k1ECDH.ARMInput
import Proofs.Secp256k1ECDH.ARMLinked
import Proofs.Secp256k1PointMul.ARMEntryFrame

namespace Crypto.Secp256k1.ECDH.ARM64

open Crypto.Secp256k1.PublicKey (orderWords valid)

open Arm64
open Crypto.Baseline (Region)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.ARM64.Imported (InstructionObservation runDecoded caller_region_read caller_region_write caller_outside_delta)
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

def frame (s : State) : Region := stackRegion s.sp 1312

def spills (s : State) : Region := regionSlice (frame s) 1216 96

def input (s : State) : Region := ⟨s.readReg64 .x1, 32⟩

def peerInput (s : State) : Region := ⟨s.readReg64 .x0, 33⟩

def output (s : State) : Region := ⟨s.readReg64 .x2, 33⟩

def constants (base : BitVec 64) : Region := ⟨base + 0x1940#64, 400⟩

def initialKey (s : State) := LiftX.bytesAt s.mem (s.readReg64 .x0)

def inputValue (s : State) := digestValue (digestAt s.mem (s.readReg64 .x1))

structure Initial (base : BitVec 64) (s : State) : Prop where
  pc : s.pc = base
  live : s.status = .Running
  aligned : s.spAligned = true
  peerRead : Readable s.mem (peerInput s)
  peerAligned : (peerInput s).base.toNat % 8 = 0
  framePeer : (frame s).Disjoint (peerInput s)
  peerOutput : (peerInput s).Disjoint (output s)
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
theorem closing_bytes : span 59 8 = callerLeave 288 := by decide +kernel

theorem spills_base (s : State) : (spills s).base = s.sp - 96#64 := by
  unfold spills frame
  rw [stackRegion_slice _ _ _ _ (by decide)]

structure Framed (s t : State) : Prop where
  pc : t.pc = s.pc + 32#64
  stack : t.sp = s.sp - 384#64
  input : t.readReg64 .x0 = s.readReg64 .x0
  output : t.readReg64 .x1 = s.readReg64 .x1
  shared : t.readReg64 .x2 = s.readReg64 .x2
  memory : t.mem = frameMem s 96#64
  live : t.status = s.status

theorem entry_spill_grant {base : BitVec 64} {s : State} (c : Initial base s) (i : Fin 12) :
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

theorem framed_effect {base : BitVec 64} {s : State} (c : Initial base s) : Framed s (framed s) := by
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
  · rfl

theorem framed_outside {base : BitVec 64} {s : State} (c : Initial base s) (p : BitVec 64)
    (outside : ¬(frame s).Contains p) : (framed s).mem.cells p = s.mem.cells p := by
  have fit : 1216 + 96 ≤ (frame s).bytes := by change 1312 ≤ 1312; decide
  have span := regionSlice_valid (frame s) 1216 96 c.frameRead.valid fit
  have away := caller_outside_delta _ span p (fun h => outside
    (regionSlice_inside _ _ _ c.frameRead.valid fit p h))
  rw [show (regionSlice (frame s) 1216 96).base = s.sp - 96#64 from spills_base s] at away
  rw [(framed_effect c).memory, frameMem]
  exact writeWords_outside _ _ _ 12 p away

/-- Intermediate state after the point loader and scalar loads. The entry
proof constructs this witness from the incoming state and the linked replay. -/
class Prefix (s : State) where
  state : State
  events : List InstructionObservation
  point : PointMul.Point

def entered (s : State) [Prefix s] := Prefix.state (s := s)
def prefixEvents (s : State) [Prefix s] := Prefix.events (s := s)
def peerPoint (s : State) [Prefix s] := Prefix.point (s := s)

structure Entered (base : BitVec 64) (s t : State) : Prop where
  pc : t.pc = base + 84#64
  input : t.readReg64 .x19 = s.readReg64 .x1
  output : t.readReg64 .x20 = s.readReg64 .x2
  stack : t.sp = s.sp - 384#64
  live : t.status = .Running
  value : (limbs t).value = inputValue s
  read : ∀ p n, s.mem.canRead p n = true → t.mem.canRead p n = true
  write : ∀ p n, s.mem.canWrite p n = true → t.mem.canWrite p n = true
  outside : ∀ p, ¬ (frame s).Contains p → t.mem.cells p = s.mem.cells p
  saves : ∀ p, (spills s).Contains p → t.mem.cells p = (framed s).mem.cells p

structure Entry (base : BitVec 64) (s : State) [Prefix s] : Prop extends Initial base s where
  path : LinkedExecution (imagesAt base) s (prefixEvents s) (entered s)
  facts : Entered base s (entered s)
  count : (prefixEvents s).length ≤ LiftX.ARM64.stepBound + 32
  peer : basePoint (initialKey s) = some (peerPoint s)
  limbs : PointAdd.ARM64.readPoint (entered s) (s.sp - 384#64 + 32#64) =
    PointAdd.ARM64.residues (peerPoint s)

theorem enter_native {base : BitVec 64} {s : State} [Prefix s] (c : Entry base s) :
    Entered base s (entered s) := c.facts

theorem entry_replay {base : BitVec 64} {s : State} [Prefix s] (c : Entry base s) :
    LinkedExecution (imagesAt base) s (prefixEvents s) (entered s) := c.path

end Crypto.Secp256k1.ECDH.ARM64
