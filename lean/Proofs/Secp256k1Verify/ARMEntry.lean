import Proofs.Secp256k1Verify.ARMCallCode
import Proofs.Secp256k1ECDH.ARMEntry

namespace Crypto.Secp256k1.Verify.ARM64
open ECDH.ARM64 (Reads run_append)
open Crypto.P256.PointLoad (read_limbs_on)
open Crypto.Secp256k1.PublicKey (orderWords valid)

open Arm64
open Crypto.Baseline (Region)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.ARM64.Imported (InstructionObservation runDecoded caller_region_read caller_region_write caller_outside_delta)
open Crypto.HMACSHA256 (stackRegion regionSlice stackRegion_slice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (enteredState frameMem writeWords_outside writeWords_canRead decodedEvents)
open Crypto.Poly1305.ARM64 (callerEnter callerLeave reserveLocals enter_caller
  checkStraightLine checkStraightLine_permitted fragment_replay)
open Crypto.Secp256k1.PointDouble.ARM64 (move)
open Crypto.Secp256k1.PointMul.ARM64 (aligned_saves)
open Crypto.P256.PointLoad.ARM64 (Readable Writable limbs)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Kzg.FrFromDigest (digestAt digestValue)

set_option maxRecDepth 42000
set_option maxHeartbeats 1200000

def closing := callerLeave 832

theorem closing_bytes : span 192 8 = closing := by decide +kernel

def frame (s : State) : Region := stackRegion s.sp 928
def spills (s : State) : Region := regionSlice (frame s) 832 96

structure Initial (base : BitVec 64) (s : State) : Prop where
  pc : s.pc = base
  live : s.status = .Running
  aligned : s.spAligned = true
  frameRead : Readable s.mem (frame s)
  frameWrite : Writable s.mem (frame s)

def framed (s : State) := runDecoded (callerEnter 832) s

theorem spills_base (s : State) : (spills s).base = s.sp - 96#64 := by
  unfold spills frame
  rw [stackRegion_slice _ _ _ _ (by decide)]

structure Framed (s t : State) : Prop where
  pc : t.pc = s.pc + 32#64
  stack : t.sp = s.sp - 928#64
  input : t.readReg64 .x0 = s.readReg64 .x0
  output : t.readReg64 .x1 = s.readReg64 .x1
  shared : t.readReg64 .x2 = s.readReg64 .x2
  target : t.readReg64 .x3 = s.readReg64 .x3
  platform : t.readReg64 .x18 = s.readReg64 .x18
  memory : t.mem = frameMem s 96#64
  live : t.status = s.status

theorem entry_spill_grant {base : BitVec 64} {s : State} (c : Initial base s) (i : Fin 12) :
    s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  have within : 832 + 8 * i.val + 8 ≤ (frame s).bytes := by
    change 832 + 8 * i.val + 8 ≤ 928
    have := i.isLt
    omega
  have permission := caller_region_write _ _ c.frameWrite.valid c.frameWrite.write _ _ within
  have spillsAddress : (frame s).base + 832#64 = s.sp - 96#64 := spills_base s
  rw [BitVec.ofNat_add, ← BitVec.add_assoc] at permission
  change s.mem.canWrite ((frame s).base + 832#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true at permission
  rwa [spillsAddress] at permission

theorem framed_effect {base : BitVec 64} {s : State} (c : Initial base s) : Framed s (framed s) := by
  unfold framed
  rw [enter_caller _ _ c.aligned (aligned_saves c.aligned) (entry_spill_grant c)]
  constructor
  · simp [reserveLocals, enteredState, State.advancePC, State.setPC, BitVec.add_assoc]
  · change s.sp - 96#64 - 832#64 = _
    bv_omega
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

theorem framed_outside {base : BitVec 64} {s : State} (c : Initial base s) (p : BitVec 64)
    (outside : ¬(frame s).Contains p) : (framed s).mem.cells p = s.mem.cells p := by
  have fit : 832 + 96 ≤ (frame s).bytes := by change 928 ≤ 928; decide
  have span := regionSlice_valid (frame s) 832 96 c.frameRead.valid fit
  have away := caller_outside_delta _ span p (fun h => outside
    (regionSlice_inside _ _ _ c.frameRead.valid fit p h))
  rw [show (regionSlice (frame s) 832 96).base = s.sp - 96#64 from spills_base s] at away
  rw [(framed_effect c).memory, frameMem]
  exact writeWords_outside _ _ _ 12 p away

theorem frame_can_read {base : BitVec 64} {s : State} (c : Initial base s) (p : BitVec 64) (n : Nat)
    (allowed : s.mem.canRead p n = true) : (framed s).mem.canRead p n = true := by
  rw [(framed_effect c).memory, frameMem]
  exact writeWords_canRead _ _ _ _ _ _ allowed

end Crypto.Secp256k1.Verify.ARM64
