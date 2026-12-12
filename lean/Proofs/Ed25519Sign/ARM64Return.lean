import Proofs.Ed25519Sign.ARM64Stages
import Proofs.Ed25519PublicKey.ARM64RootABI

namespace Crypto.Ed25519.Sign.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (checkStraightLine leave_caller releaseLocals)
open Crypto.Ed25519.PublicKey.ARM64 (PublicKeyABI)
open Crypto.HMACSHA256.ARM64 (restoreState restoreRegs savedRegister restored_register
  writeWords writeWords_byte read64_byte)

def writeResult : List Instr :=
  [.addSubImm .W64 .ADD .x15 .sp 0 false,
    .addSubImm .W64 .ADD .x13 .x15 64 false,
    .addSubImm .W64 .ADD .x14 .x20 0 false,
    .ldp .W64 false .x9 .x10 (.Offset .x13 0),
    .ldp .W64 false .x11 .x12 (.Offset .x13 16),
    .stp .W64 .x9 .x10 (.Offset .x14 0),
    .stp .W64 .x11 .x12 (.Offset .x14 16),
    .moveWide .W64 .MOVZ .x0 0 0]

theorem write_result_decodes : checkStraightLine program 236 writeResult = true := by
  decide +kernel

def writeSource (s : State) := s.sp + 64#64
def writeDestination (s : State) := s.readReg64 .x20

structure WriteResultAccess (s : State) : Prop where
  aligned : s.spAligned = true
  source : ∀ i : Fin 4, s.mem.canRead (writeSource s + BitVec.ofNat 64 (8 * i.val)) 8 = true
  destination : ∀ i : Fin 4, s.mem.canWrite (writeDestination s + BitVec.ofNat 64 (8 * i.val)) 8 = true

structure WriteResultEffect (s t : State) : Prop where
  copied : t.mem = writeWords s.mem (writeDestination s)
      (fun i => s.mem.read64 (writeSource s + BitVec.ofNat 64 (8 * i))) 4
  pc : t.pc = s.pc + 32#64
  stack : t.sp = s.sp
  status : t.readReg64 .x0 = 0#64
  live : t.status = s.status

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem writeResult_effect (s : State) (ready : WriteResultAccess s) :
    WriteResultEffect s (runDecoded writeResult s) := by
  have r0 := ready.source 0
  have r1 := ready.source 1
  have r2 := ready.source 2
  have r3 := ready.source ⟨3, by decide⟩
  have w0 := ready.destination 0
  have w1 := ready.destination 1
  have w2 := ready.destination 2
  have w3 := ready.destination ⟨3, by decide⟩
  have aligned := ready.aligned
  simp (config := {decide := true}) [writeSource, writeDestination, State.readReg64, State.readReg,
    RegFile.read, BitVec.add_assoc] at r0 r1 r2 r3 w0 w1 w2 w3
  unfold State.spAligned at aligned
  constructor <;>
    simp (config := {decide := true}) [writeResult, writeSource, writeDestination, writeWords,
      runDecoded, execInstWithSvc, execLdp, execStp, execAddSubImm, execMoveWide,
      evalAddSub, addWithCarry64_add, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, evalAddrMode, State.readReg64, State.writeReg,
      State.writeReg64, State.readReg, RegFile.read, RegFile.write,
      State.advancePC, State.setMem, Memory.readSized, Memory.writeSized,
      r0, r1, r2, r3, w0, w1, w2, w3, BitVec.add_assoc, State.spAligned, aligned]

theorem writeResult_byte (s : State) (ready : WriteResultAccess s) (i : Fin 32) :
    (runDecoded writeResult s).mem.read8 (writeDestination s + BitVec.ofNat 64 i.val) =
      s.mem.read8 (writeSource s + BitVec.ofNat 64 i.val) := by
  rw [(writeResult_effect s ready).copied]
  let inner : Fin 8 := ⟨i.val % 8, Nat.mod_lt _ (by decide)⟩
  have copied := writeWords_byte s.mem (writeDestination s)
    (fun j => s.mem.read64 (writeSource s + BitVec.ofNat 64 (8 * j)))
    4 (i.val / 8) inner (by have := i.isLt; omega) (by decide)
  have addr (p : BitVec 64) : p + BitVec.ofNat 64 (8 * (i.val / 8)) +
      BitVec.ofNat 64 inner.val = p + BitVec.ofNat 64 i.val := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show inner.val = i.val % 8 from rfl, Nat.div_add_mod]
  rw [read64_byte, addr, addr] at copied
  exact copied

structure SavedFrame (s ready : State) : Prop where
  stack : ready.sp = s.sp - 576#64
  aligned : ((ready.sp + 480#64) &&& 15#64 == 0#64) = true
  readable : ∀ i : Fin 12, ready.mem.canRead (ready.sp + 480#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  slots : ∀ i : Fin 12, ready.mem.read64 (ready.sp + 480#64 + BitVec.ofNat 64 (8 * i.val)) =
    s.readReg64 (savedRegister i.val)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem restore_effect (s ready : State) (live : ready.status = s.status)
    (zero : ready.readReg64 .x0 = 0#64) (frame : SavedFrame s ready) :
    let out := runDecoded restore ready
    PublicKeyABI s out ∧ out.mem = ready.mem := by
  let released := releaseLocals ready 480#12
  have actual : runDecoded restore ready = restoreState released 96#64 :=
    leave_caller ready 480#12 frame.aligned frame.readable
  rw [actual]
  have releaseSP : released.sp = ready.sp + 480#64 := rfl
  have releaseMem : released.mem = ready.mem := rfl
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, rfl⟩
  · change released.sp + 96#64 = s.sp
    rw [releaseSP, frame.stack, BitVec.add_assoc]
    exact BitVec.sub_add_cancel _ _
  · change released.mem.read64 (released.sp + 8#64) = s.readReg64 .lr
    rw [releaseMem, releaseSP]
    exact frame.slots ⟨1, by decide⟩
  · intro i
    rw [restored_register, releaseMem, releaseSP]
    exact frame.slots i
  · simpa (config := {decide := true}) [restoreState, restoreRegs, released, releaseLocals,
      State.readReg64, State.writeReg64, State.advancePC, State.setPC, RegFile.read, RegFile.write] using zero
  · exact live

#print axioms write_result_decodes
#print axioms writeResult_effect
#print axioms writeResult_byte
#print axioms restore_effect

end Crypto.Ed25519.Sign.ARM64
