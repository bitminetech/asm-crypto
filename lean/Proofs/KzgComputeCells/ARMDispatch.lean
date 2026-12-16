import Proofs.KzgComputeCells.ARMParser
import Proofs.KzgComputeCells.ARMCoeffInvoke
import Proofs.KzgComputeCells.ARMExtendInvoke
import Proofs.KzgComputeCells.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCells.ARM64

open Arm64 (State)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Arm64
open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (run_append call_state)
open Crypto.ChaCha20.ARM64 (execute)

theorem direct_bl (d : Word) (s : State) :
    execInstWithSvc noSyscalls (.bl d) s =
      (s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + d) := rfl

theorem send_parse {base : Word} {s u : State} {n : Nat}
    (pc : u.pc = base + 60#64)
    (stack : u.sp = localStack s)
    (live : u.status = .Running)
    (r0 : u.readReg64 .x19 = (buffers s n).input.base)
    (r1 : u.readReg64 .x20 = (buffers s n).scratch.base)
    (r2 : u.readReg64 .x21 = (buffers s n).output.base)
    : let v := runDecoded (prepareParse ++ [parseCall]) u
      ParseArgs base s v n ∧
      v.status = .Running ∧ v.mem = u.mem ∧ v.readReg64 .lr = base + 80#64 ∧
      v.readReg64 .x21 = (buffers s n).output.base ∧
      v.readReg64 .x22 = (buffers s n).poly.base := by
  dsimp only
  rw [run_append,prepare_parse_effect u]
  have site : (parseReady u).pc = base + BitVec.ofNat 64 arm64ParseCall := by
    change u.pc + 16#64 = _
    rw [pc,BitVec.add_assoc]
    rfl
  simp only [runDecoded,List.foldl_cons,List.foldl_nil,parseCall,direct_bl]
  rw [site]
  have target : base + BitVec.ofNat 64 arm64ParseCall + BitVec.ofInt 64
      (arm64ParseDelta - arm64ParseCall) = parseBase base := by
    rw [BitVec.add_assoc]
    rfl
  rw [target]
  simp only [State.readReg64] at r0 r1 r2
  simp (config := {decide := true}) [RegFile.read,Reg.x19,Reg.x20,Reg.x21,Reg.x22,Reg.x23] at r0 r1 r2
  refine ⟨⟨rfl, ?_, ?_, ?_, ?_⟩,?_⟩
  all_goals simp (config := {decide := true}) [State.readReg64,State.writeReg64,State.setPC,RegFile.write,RegFile.read,Reg.x19,Reg.x20,Reg.x21,Reg.x22,Reg.x23,Reg.lr,live,parseReady,pc,stack,r0,r1,r2,
    countAddress,BitVec.add_assoc,BitVec.add_sub_cancel]
  all_goals try simp only [buffers,Buffers.input,Buffers.poly,Buffers.scratch,Buffers.inverseRoots,
    Buffers.values,Buffers.forwardRoots,regionSlice,BitVec.add_assoc]
  all_goals rfl


theorem send_coeff {base : Word} {s u : State} {n : Nat}
    (pc : u.pc = base + 84#64)
    (stack : u.sp = localStack s)
    (live : u.status = .Running)
    (r2 : u.readReg64 .x21 = (buffers s n).output.base)
    (r3 : u.readReg64 .x22 = (buffers s n).poly.base)
    : let v := runDecoded (prepareCoeff ++ [coeffCall]) u
      CoeffArgs base s v n ∧
      v.status = .Running ∧ v.mem = u.mem ∧ v.readReg64 .lr = base + 100#64 ∧
      v.readReg64 .x21 = (buffers s n).output.base ∧
      v.readReg64 .x22 = (buffers s n).poly.base ∧
      v.readReg64 .x23 = (buffers s n).inverseRoots.base := by
  dsimp only
  rw [run_append,prepare_coeff_effect u]
  have site : (coeffReady u).pc = base + BitVec.ofNat 64 arm64CoeffCall := by
    change u.pc + 12#64 = _
    rw [pc,BitVec.add_assoc]
    rfl
  simp only [runDecoded,List.foldl_cons,List.foldl_nil,coeffCall,direct_bl]
  rw [site]
  have target : base + BitVec.ofNat 64 arm64CoeffCall + BitVec.ofInt 64
      (arm64CoeffDelta - arm64CoeffCall) = coeffBase base := by
    rw [BitVec.add_assoc]
    rfl
  rw [target]
  simp only [State.readReg64] at r2 r3
  simp (config := {decide := true}) [RegFile.read,Reg.x19,Reg.x20,Reg.x21,Reg.x22,Reg.x23] at r2 r3
  refine ⟨⟨rfl, ?_, ?_, ?_⟩,?_⟩
  all_goals simp (config := {decide := true}) [State.readReg64,State.writeReg64,State.setPC,RegFile.write,RegFile.read,Reg.x19,Reg.x20,Reg.x21,Reg.x22,Reg.x23,Reg.lr,live,coeffReady,pc,stack,r2,r3,
    countAddress,BitVec.add_assoc,BitVec.add_sub_cancel]
  all_goals try simp only [buffers,Buffers.input,Buffers.poly,Buffers.scratch,Buffers.inverseRoots,
    Buffers.values,Buffers.forwardRoots,regionSlice,BitVec.add_assoc]
  all_goals rfl


theorem send_extend {base : Word} {s u : State} {n : Nat}
    (pc : u.pc = base + 100#64)
    (stack : u.sp = localStack s)
    (live : u.status = .Running)
    (r2 : u.readReg64 .x21 = (buffers s n).output.base)
    (r3 : u.readReg64 .x22 = (buffers s n).poly.base)
    (r4 : u.readReg64 .x23 = (buffers s n).inverseRoots.base)
    : let v := runDecoded (prepareExtend ++ [extendCall]) u
      ExtendArgs base s v n ∧
      v.status = .Running ∧ v.mem = u.mem ∧ v.readReg64 .lr = base + 120#64 := by
  dsimp only
  rw [run_append,prepare_extend_effect u]
  have site : (extendReady u).pc = base + BitVec.ofNat 64 arm64ExtendCall := by
    change u.pc + 16#64 = _
    rw [pc,BitVec.add_assoc]
    rfl
  simp only [runDecoded,List.foldl_cons,List.foldl_nil,extendCall,direct_bl]
  rw [site]
  have target : base + BitVec.ofNat 64 arm64ExtendCall + BitVec.ofInt 64
      (arm64ExtendDelta - arm64ExtendCall) = extendBase base := by
    rw [BitVec.add_assoc]
    rfl
  rw [target]
  simp only [State.readReg64] at r2 r3 r4
  simp (config := {decide := true}) [RegFile.read,Reg.x19,Reg.x20,Reg.x21,Reg.x22,Reg.x23] at r2 r3 r4
  refine ⟨⟨rfl, ?_, ?_, ?_, ?_, ?_⟩,?_⟩
  all_goals simp (config := {decide := true}) [State.readReg64,State.writeReg64,State.setPC,RegFile.write,RegFile.read,Reg.x19,Reg.x20,Reg.x21,Reg.x22,Reg.x23,Reg.lr,live,extendReady,pc,stack,r2,r3,r4,
    countAddress,BitVec.add_assoc,BitVec.add_sub_cancel]
  all_goals try simp only [buffers,Buffers.input,Buffers.poly,Buffers.scratch,Buffers.inverseRoots,
    Buffers.values,Buffers.forwardRoots,regionSlice,BitVec.add_assoc]
  all_goals rfl

end Crypto.Kzg.ComputeCells.ARM64
