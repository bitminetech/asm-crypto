import Proofs.KzgComputeCellsAndKzgProofs.ARMParser
import Proofs.KzgComputeCellsAndKzgProofs.ARMCoeffInvoke
import Proofs.KzgComputeCellsAndKzgProofs.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCellsAndKzgProofs.ARM64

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

structure Fk20Args (base : Word) (s u : State) (n : Nat) : Prop where
  pc : u.pc = fk20Base base
  stack : u.sp = localStack s
  setup : u.readReg64 .x0 = (buffers s n).setup.base
  poly : u.readReg64 .x1 = (buffers s n).poly.base
  arena : u.readReg64 .x2 = (buffers s n).arena.base
  output : u.readReg64 .x3 = (buffers s n).output.base
  out : u.readReg64 .x4 = (buffers s n).out.base

theorem send_parse {base : Word} {s u : State} {n : Nat}
    (pc : u.pc = base + 68#64)
    (stack : u.sp = localStack s)
    (live : u.status = .Running)
    (r0 : u.readReg64 .x19 = (buffers s n).setup.base)
    (r1 : u.readReg64 .x20 = (buffers s n).input.base)
    (r2 : u.readReg64 .x21 = (buffers s n).scratch.base)
    (r3 : u.readReg64 .x22 = (buffers s n).output.base)
    (r4 : u.readReg64 .x23 = (buffers s n).out.base)
    : let v := runDecoded (prepareParse ++ [parseCall]) u
      ParseArgs base s v n ∧
      v.status = .Running ∧ v.mem = u.mem ∧ v.readReg64 .lr = base + 88#64 ∧
      v.readReg64 .x19 = (buffers s n).setup.base ∧
      v.readReg64 .x22 = (buffers s n).output.base ∧
      v.readReg64 .x23 = (buffers s n).out.base ∧
      v.readReg64 .x24 = (buffers s n).poly.base := by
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
  simp only [State.readReg64] at r0 r1 r2 r3 r4
  simp (config := {decide := true}) [RegFile.read,Reg.x19,Reg.x20,Reg.x21,Reg.x22,Reg.x23,Reg.x24] at r0 r1 r2 r3 r4
  refine ⟨⟨rfl, ?_, ?_, ?_, ?_⟩,?_⟩
  all_goals simp (config := {decide := true}) [State.readReg64,State.writeReg64,State.setPC,RegFile.write,RegFile.read,Reg.x19,Reg.x20,Reg.x21,Reg.x22,Reg.x23,Reg.x24,Reg.lr,live,parseReady,pc,stack,r0,r1,r2,r3,r4,
    countAddress,BitVec.add_assoc,BitVec.add_sub_cancel]
  all_goals try simp only [buffers,Buffers.input,Buffers.poly,Buffers.scratch,Buffers.inverseRoots,
    Buffers.arena,Buffers.setup,Buffers.out,regionSlice,BitVec.add_assoc]
  all_goals rfl


theorem send_coeff {base : Word} {s u : State} {n : Nat}
    (pc : u.pc = base + 92#64)
    (stack : u.sp = localStack s)
    (live : u.status = .Running)
    (r0 : u.readReg64 .x19 = (buffers s n).setup.base)
    (r3 : u.readReg64 .x22 = (buffers s n).output.base)
    (r4 : u.readReg64 .x23 = (buffers s n).out.base)
    (r5 : u.readReg64 .x24 = (buffers s n).poly.base)
    : let v := runDecoded (prepareCoeff ++ [coeffCall]) u
      CoeffArgs base s v n ∧
      v.status = .Running ∧ v.mem = u.mem ∧ v.readReg64 .lr = base + 104#64 ∧
      v.readReg64 .x19 = (buffers s n).setup.base ∧
      v.readReg64 .x22 = (buffers s n).output.base ∧
      v.readReg64 .x23 = (buffers s n).out.base ∧
      v.readReg64 .x24 = (buffers s n).poly.base := by
  dsimp only
  rw [run_append,prepare_coeff_effect u]
  have site : (coeffReady u).pc = base + BitVec.ofNat 64 arm64CoeffCall := by
    change u.pc + 8#64 = _
    rw [pc,BitVec.add_assoc]
    rfl
  simp only [runDecoded,List.foldl_cons,List.foldl_nil,coeffCall,direct_bl]
  rw [site]
  have target : base + BitVec.ofNat 64 arm64CoeffCall + BitVec.ofInt 64
      (arm64CoeffDelta - arm64CoeffCall) = coeffBase base := by
    rw [BitVec.add_assoc]
    rfl
  rw [target]
  simp only [State.readReg64] at r0 r3 r4 r5
  simp (config := {decide := true}) [RegFile.read,Reg.x19,Reg.x20,Reg.x21,Reg.x22,Reg.x23,Reg.x24] at r0 r3 r4 r5
  refine ⟨⟨rfl, ?_, ?_, ?_⟩,?_⟩
  all_goals simp (config := {decide := true}) [State.readReg64,State.writeReg64,State.setPC,RegFile.write,RegFile.read,Reg.x19,Reg.x20,Reg.x21,Reg.x22,Reg.x23,Reg.x24,Reg.lr,live,coeffReady,pc,stack,r0,r3,r4,r5,
    countAddress,BitVec.add_assoc,BitVec.add_sub_cancel]
  all_goals try simp only [buffers,Buffers.input,Buffers.poly,Buffers.scratch,Buffers.inverseRoots,
    Buffers.arena,Buffers.setup,Buffers.out,regionSlice,BitVec.add_assoc]
  all_goals rfl


theorem send_fk20 {base : Word} {s u : State} {n : Nat}
    (pc : u.pc = base + 104#64)
    (stack : u.sp = localStack s)
    (live : u.status = .Running)
    (r0 : u.readReg64 .x19 = (buffers s n).setup.base)
    (r3 : u.readReg64 .x22 = (buffers s n).output.base)
    (r4 : u.readReg64 .x23 = (buffers s n).out.base)
    (r5 : u.readReg64 .x24 = (buffers s n).poly.base)
    : let v := runDecoded (prepareFk20 ++ [fk20Call]) u
      Fk20Args base s v n ∧
      v.status = .Running ∧ v.mem = u.mem ∧ v.readReg64 .lr = base + 128#64 := by
  dsimp only
  rw [run_append,prepare_fk20_effect u]
  have site : (fk20Ready u).pc = base + BitVec.ofNat 64 arm64Fk20Call := by
    change u.pc + 20#64 = _
    rw [pc,BitVec.add_assoc]
    rfl
  simp only [runDecoded,List.foldl_cons,List.foldl_nil,fk20Call,direct_bl]
  rw [site]
  have target : base + BitVec.ofNat 64 arm64Fk20Call + BitVec.ofInt 64
      (arm64Fk20Delta - arm64Fk20Call) = fk20Base base := by
    rw [BitVec.add_assoc]
    rfl
  rw [target]
  simp only [State.readReg64] at r0 r3 r4 r5
  simp (config := {decide := true}) [RegFile.read,Reg.x19,Reg.x20,Reg.x21,Reg.x22,Reg.x23,Reg.x24] at r0 r3 r4 r5
  refine ⟨⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩,?_⟩
  all_goals simp (config := {decide := true}) [State.readReg64,State.writeReg64,State.setPC,RegFile.write,RegFile.read,Reg.x19,Reg.x20,Reg.x21,Reg.x22,Reg.x23,Reg.x24,Reg.lr,live,fk20Ready,pc,stack,r0,r3,r4,r5,
    countAddress,BitVec.add_assoc,BitVec.add_sub_cancel]
  all_goals try simp only [buffers,Buffers.input,Buffers.poly,Buffers.scratch,Buffers.inverseRoots,
    Buffers.arena,Buffers.setup,Buffers.out,regionSlice,BitVec.add_assoc]
  all_goals rfl


end Crypto.Kzg.ComputeCellsAndKzgProofs.ARM64
