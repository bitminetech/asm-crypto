import Proofs.BlsFpSignBit.ARMStandardArithmetic
import Proofs.BlsFpNeg.ARM64Serial
import Proofs.BlsFpMul.ARMCorrections
import Proofs.Poly1305.ARM64BlockMultiply

namespace Crypto.BlsFpSignBit.ARM64.StandardCall

open Arm64 (State)
open Crypto.BlsFpSignBit.Standard
open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.BlsFpMul.ARM64 (TableReads)
open Crypto.BlsFpNeg (modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords inputWords outputWords difference loadConstants)

def modulusPointer (s : State) : BitVec 64 := s.pc + BitVec.ofInt 64 (arm64ModulusDelta - 44)
theorem modulusPointer_bits (s : State) : modulusPointer s = s.pc + 55068#64 := rfl

def loaded (s : State) : State := runDecoded (loadInput ++ [locateModulus] ++ loadConstants) s

structure LoadFacts (initial result : State) : Prop where
  readInput : inputWords result = readWords initial.mem initial.sp
  readModulus : outputWords result = readWords initial.mem (modulusPointer initial)
  memory : result.mem = initial.mem
  stack : result.sp = initial.sp
  status : result.status = initial.status
  output : result.readReg64 .x19 = initial.readReg64 .x19
  pc : result.pc = initial.pc + 28#64

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem load_effect (s : State) (aligned : s.spAligned = true) (input : TableReads s.mem s.sp)
    (pool : TableReads s.mem (modulusPointer s)) : LoadFacts s (loaded s) := by
  have i0 := input.first
  have i1 := input.second
  have i2 := input.third
  have i3 := input.fourth
  have i4 := input.fifth
  have i5 := input.sixth
  have p0 := pool.first
  have p1 := pool.second
  have p2 := pool.third
  have p3 := pool.fourth
  have p4 := pool.fifth
  have p5 := pool.sixth
  simp only [State.spAligned] at aligned
  simp only [modulusPointer_bits, BitVec.add_assoc, BitVec.reduceAdd] at p0 p1 p2 p3 p4 p5
  constructor <;>
    simp (config := {decide := true}) [loaded, loadInput, locateModulus, loadConstants, modulusPointer_bits, arm64ModulusDelta,
      runDecoded, Arm64.execInstWithSvc, Arm64.execLdp, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
      Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.Memory.readSized, State.readReg, State.writeReg,
      State.readReg64, State.writeReg64, State.spAligned, State.advancePC, State.setPC,
      Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6,
      Arm64.Reg.x7, Arm64.Reg.x8, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12,
      Arm64.Reg.x13, Arm64.Reg.x14, Arm64.Reg.x16, Arm64.Reg.x19, inputWords, outputWords, readWords,
      aligned, i0, i1, i2, i3, i4, i5, p0, p1, p2, p3, p4, p5, BitVec.add_assoc]

def arithmetic (s : State) : State := runDecoded (difference ++ compare ++ [readBorrow]) s

structure ArithmeticFacts (initial result : State) : Prop where
  memory : result.mem = initial.mem
  stack : result.sp = initial.sp
  status : result.status = initial.status
  output : result.readReg64 .x19 = initial.readReg64 .x19
  pc : result.pc = initial.pc + 52#64

set_option maxRecDepth 16000 in
set_option maxHeartbeats 7000000 in
theorem arithmetic_facts (s : State) : ArithmeticFacts s (arithmetic s) := by
  constructor <;>
    simp (config := {decide := true}) [arithmetic, difference, compare, readBorrow, runDecoded,
      Arm64.execInstWithSvc, Arm64.execAddSubShift, Arm64.execAddSubCarry, Arm64.evalAddSub,
      Arm64.execCondSelect, State.readReg, State.writeReg, State.readReg64, State.writeReg64,
      State.spAligned, State.advancePC, State.setPC, State.setPState, Arm64.RegFile.read, Arm64.RegFile.write,
      Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x13,
      Arm64.Reg.x14, Arm64.Reg.x19, Arm64.Reg.xzr, BitVec.add_assoc]

theorem arithmetic_value (s : State) (modulus : outputWords s = modulusWords) :
    (arithmetic s).readReg64 .x9 = signWord (inputWords s) := by
  rw [arithmetic, run_append, run_append]
  exact sign_arithmetic s modulus

def signed (s : State) : State := runDecoded body s

structure SignResult (s out : State) : Prop where
  memory : out.mem = s.mem.write64 (s.readReg64 .x19) (signWord (readWords s.mem s.sp))
  stack : out.sp = s.sp
  status : out.status = s.status
  pc : out.pc = s.pc + 84#64

abbrev SignFacts (s : State) := SignResult s (signed s)

private theorem body_parts (s : State) : signed s = runDecoded [emit] (arithmetic (loaded s)) := by
  let loads := loadInput ++ [locateModulus] ++ loadConstants
  let compute := difference ++ compare ++ [readBorrow]
  have split : body = loads ++ (compute ++ [emit]) := by
    simp only [body, loads, compute, List.append_assoc, List.cons_append, List.nil_append]
  calc
    _ = runDecoded (loads ++ (compute ++ [emit])) s := congrArg (fun code => runDecoded code s) split
    _ = runDecoded (compute ++ [emit]) (loaded s) := run_append loads _ s
    _ = _ := run_append compute [emit] (loaded s)

private theorem emit_effect (s : State) (permitted : s.mem.canWrite (s.readReg64 .x19) 8 = true) :
    runDecoded [emit] s = (s.setMem (s.mem.write64 (s.readReg64 .x19) (s.readReg64 .x9))).advancePC := by
  have allowed := permitted
  simp (config := {decide := true}) [State.readReg64, State.readReg, Arm64.Reg.x19, Arm64.RegFile.read] at allowed
  simp [emit, runDecoded, Arm64.execInstWithSvc, Arm64.execStr, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
    Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.Memory.writeSized,
    State.readReg, State.readReg64, Arm64.Reg.x19, Arm64.Reg.x9, Arm64.RegFile.read, allowed]

private theorem emitted_result (s p : State)
    (granted : p.mem.canWrite (p.readReg64 .x19) 8 = true)
    (memory : p.mem = s.mem) (stack : p.sp = s.sp) (status : p.status = s.status)
    (output : p.readReg64 .x19 = s.readReg64 .x19)
    (value : p.readReg64 .x9 = signWord (readWords s.mem s.sp)) (pc : p.pc = s.pc + 80#64) :
    SignResult s (runDecoded [emit] p) := by
  rw [emit_effect _ granted]
  refine ⟨?_, stack, status, ?_⟩
  · change p.mem.write64 (p.readReg64 .x19) (p.readReg64 .x9) = _
    rw [memory, output, value]
  · change p.pc + 4#64 = _
    rw [pc, BitVec.add_assoc]
    rfl

attribute [local irreducible] signed loaded arithmetic

theorem sign_effect (s : State) (aligned : s.spAligned = true) (input : TableReads s.mem s.sp)
    (pool : TableReads s.mem (modulusPointer s)) (modulus : readWords s.mem (modulusPointer s) = modulusWords)
    (write : s.mem.canWrite (s.readReg64 .x19) 8 = true) : SignFacts s := by
  have loadedFacts := load_effect s aligned input pool
  let calculated := arithmetic (loaded s)
  have calcFacts := arithmetic_facts (loaded s)
  have value := (arithmetic_value (loaded s) (loadedFacts.readModulus.trans modulus)).trans
    (congrArg signWord loadedFacts.readInput)
  have memory : calculated.mem = s.mem := calcFacts.memory.trans loadedFacts.memory
  have output : calculated.readReg64 .x19 = s.readReg64 .x19 := calcFacts.output.trans loadedFacts.output
  have granted : calculated.mem.canWrite (calculated.readReg64 .x19) 8 = true := by
    rw [memory, output]
    exact write
  have pc : calculated.pc = s.pc + 80#64 := by
    rw [show calculated.pc = _ from calcFacts.pc, loadedFacts.pc, BitVec.add_assoc]
    rfl
  have emitted := emitted_result s calculated granted memory (calcFacts.stack.trans loadedFacts.stack)
    (calcFacts.status.trans loadedFacts.status) output value pc
  change SignResult s (signed s)
  rw [body_parts]
  exact emitted

end Crypto.BlsFpSignBit.ARM64.StandardCall
