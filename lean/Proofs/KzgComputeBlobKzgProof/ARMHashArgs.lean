import Proofs.KzgComputeBlobKzgProof.ARMValidateTest
import Proofs.KzgFrPow.ARMSetup

set_option autoImplicit false

namespace Crypto.Kzg.ComputeBlobKzgProof.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded InstructionObservation instructionObservation address_delta loaded_fetch_of_fetch)
open Crypto.ARM64.Linked (LinkedExecution replay_linked Operation)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Kzg.FrPow.ARM64 (SaveGrants)
open Crypto.Kzg.FrFromU64.ARM64 (branch_reg)
open Crypto.HMACSHA256.ARM64 (enteredState enter_code frameMem saveCode decodedEvents)
open Crypto.Poly1305.ARM64 (run_append call_state fragment_replay checkStraightLine_permitted decodeAt)
open Crypto.X25519.Mul.ARM64 (mov movz)


set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

def hashReady (s : State) : State :=
  let a := s.writeReg64 .x3 (s.readReg64 .x25)
  let b := (a.writeReg64 .x0 (s.readReg64 .x20)).writeReg64 .x1 (s.readReg64 .x21)
  let c := (b.writeReg64 .x2 (s.readReg64 .x25 + 208#64)).writeReg64 .x9 131240#64
  (c.setMem (s.mem.write64 (s.readReg64 .x25 + 208#64) 131240#64)).setPC (s.pc + 28#64)

theorem prepare_hash_effect (s : State) (grant : s.mem.canWrite (s.readReg64 .x25 + 208#64) 8 = true) :
    runDecoded prepareHash s = hashReady s := by
  simp (config := {decide := true}) [State.readReg64, RegFile.read,Reg.x25] at grant
  simp (config := {decide := true}) [prepareHash,hashReady,runDecoded,execute,mov,movz,
    execInstWithSvc,execLogicalShift,Crypto.ARM64.Imported.addWithCarry64_add,execAddSubImm,evalAddSub,
    evalLogical,shiftVal,shift64,execMoveWide,execStr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
    AddrMode.baseReg,MemWidth.bytes,Memory.writeSized,State.setMem,State.writeReg,State.readReg,
    State.writeReg64,State.readReg64,State.advancePC,State.setPC,RegFile.read,RegFile.write,Reg.x0,Reg.x1,
    Reg.x2,Reg.x3,Reg.x9,Reg.x19,Reg.x20,Reg.x21,Reg.x25,Reg.xzr,BitVec.add_assoc,grant]
  funext i
  by_cases h : i = 9#5 <;> simp_all (config := {decide := true})

open Crypto.HMACSHA256 (regionSlice)

structure HashArgs (base : Word) (s u : State) (n : Nat) : Prop where
  pc : u.pc = hashBase base
  stack : u.sp = localStack s
  input : u.readReg64 .x0 = (buffers s n).input.base
  key : u.readReg64 .x1 = (buffers s n).encoded.base
  work : u.readReg64 .x2 = (buffers s n).transcript.base
  digest : u.readReg64 .x3 = (buffers s n).scalar.base

theorem send_hash {base : Word} {s u : State} {n : Nat}
    (pc : u.pc = base + 108#64)
    (stack : u.sp = localStack s)
    (live : u.status = .Running)
    (grant : u.mem.canWrite (u.readReg64 .x25 + 208#64) 8 = true)
    (r0 : u.readReg64 .x20 = (buffers s n).input.base)
    (comm : u.readReg64 .x21 = (buffers s n).encoded.base)
    (r1 : u.readReg64 .x25 = (buffers s n).scalar.base)
    (r2 : u.readReg64 .x23 = (buffers s n).output.base)
    : let v := runDecoded (prepareHash ++ [hashCall]) u
      HashArgs base s v n ∧
      v.status = .Running ∧ v.mem = u.mem.write64 (buffers s n).transcript.base 131240#64 ∧ v.readReg64 .lr = base + 140#64 ∧
      v.readReg64 .x20 = (buffers s n).input.base ∧
      v.readReg64 .x21 = (buffers s n).encoded.base ∧
      v.readReg64 .x23 = (buffers s n).output.base ∧
      v.readReg64 .x25 = (buffers s n).scalar.base ∧
      v.readReg64 .x24 = u.readReg64 .x24 ∧ v.readReg64 .x19 = u.readReg64 .x19 := by
  dsimp only
  rw [run_append,prepare_hash_effect u grant]
  have site : (hashReady u).pc = base + BitVec.ofNat 64 arm64HashCall := by
    change u.pc + 28#64 = _
    rw [pc,BitVec.add_assoc]
    rfl
  simp only [runDecoded,List.foldl_cons,List.foldl_nil,hashCall,direct_bl]
  rw [site]
  have target : base + BitVec.ofNat 64 arm64HashCall + BitVec.ofInt 64
      (arm64HashDelta - arm64HashCall) = hashBase base := by
    rw [BitVec.add_assoc]
    rfl
  rw [target]
  simp only [State.readReg64] at r0 comm r1 r2
  simp (config := {decide := true}) [RegFile.read,Reg.x19,Reg.x20,Reg.x21,Reg.x22,Reg.x23,Reg.x24,Reg.x25] at r0 comm r1 r2
  refine ⟨⟨rfl, ?_, ?_, ?_, ?_, ?_⟩,?_⟩
  all_goals simp (config := {decide := true}) [State.readReg64,State.writeReg64,State.setPC,State.setMem,RegFile.write,RegFile.read,Reg.x19,Reg.x20,Reg.x21,Reg.x22,Reg.x23,Reg.x24,Reg.x24,Reg.x25,Reg.lr,live,hashReady,pc,stack,r0,comm,r1,r2,
    countAddress,BitVec.add_assoc,BitVec.add_sub_cancel]
  all_goals try simp only [buffers,Buffers.input,Buffers.encoded,Buffers.scalar,Buffers.transcript,Buffers.scalar,Buffers.poly,Buffers.scratch,regionSlice,BitVec.add_assoc,true_and]
  all_goals rfl


end Crypto.Kzg.ComputeBlobKzgProof.ARM64
