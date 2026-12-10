import Proofs.BlsFpFromBytes.RISCVStandardChoice

namespace Crypto.BlsFpFromBytes.StandardRISCV64

open Crypto.BlsFpFromBytes.Standard
open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Reg)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.X25519.Add.RISCV64 (scalar)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.BlsFpNeg.ARM64 (nthWord)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpToBytes (reverseWords)
open Crypto.BlsFpCanonical.RISCV64 (frameMemory frameBase framed)

def setupState (s : CPU) : CPU :=
  {(((s.put 10#5 (s.reg 2#5)).put 11#5 (s.reg 29#5 + 104#64)).put 12#5 (s.reg 9#5)) with
    pc := s.pc + 20#64
    mem := writeWords s.mem (s.reg 2#5) (nthWord (inputRegs s)) 6}

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3500000 in
theorem setup_effect (s : CPU) : execute validSetup s = setupState s := by
  simp (config := {decide := true}) [validSetup, execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.store,
    setupState, nthWord, inputRegs, CPU.reg, CPU.advance, CPU.put, CPU.write, writeWords, BitVec.add_assoc]

theorem decision_stack (s : CPU) : (decided s).reg 2#5 = frameBase s := by
  rw [decision_reg _ _ (by unfold scratchReg; decide),
    located_reg _ _ (by decide) (by decide), loaded_reg _ _ (by decide +kernel)]
  simp (config := {decide := true}) [savedDestination, framed, CPU.reg, CPU.put]

theorem decision_destination (s : CPU) : (decided s).reg 9#5 = s.reg 11#5 := by
  rw [decision_reg _ _ (by unfold scratchReg; decide),
    located_reg _ _ (by decide) (by decide), loaded_reg _ _ (by decide +kernel)]
  simp (config := {decide := true}) [savedDestination, CPU.reg, CPU.put]

theorem decision_words {base : Addr} (c : Invocation base) :
    inputRegs (decided c.cpu) = reverseWords (readLimbs c.cpu.mem (c.cpu.reg 10#5)) := by
  rw [← input_preserved c, ← located_words]
  unfold inputRegs
  rw [decision_reg _ 12 (by unfold scratchReg; decide), decision_reg _ 13 (by unfold scratchReg; decide),
      decision_reg _ 14 (by unfold scratchReg; decide), decision_reg _ 15 (by unfold scratchReg; decide),
      decision_reg _ 16 (by unfold scratchReg; decide), decision_reg _ 17 (by unfold scratchReg; decide)]

theorem decision_radix {base : Addr} (c : Invocation base) :
    (decided c.cpu).reg 29#5 + 104#64 = (radixRegion base).base := by
  rw [decision_reg _ _ (by unfold scratchReg; decide), located_pool, c.pc, modulusAt,
    BitVec.add_assoc]
  rfl

def prepared (s : CPU) : CPU := setupState (decided s)
def called (s : CPU) : CPU := call.step (prepared s)
def continueAt (base : Addr) : Addr := base + 632#64

theorem prepared_pc {base : Addr} (c : Invocation base) (valid : c.valid) :
    (prepared c.cpu).pc = base + 628#64 := by
  change (decided c.cpu).pc + 20#64 = _
  rw [decision_pc, if_pos valid, BitVec.add_assoc]; rfl

theorem call_effect (s : CPU) (base : Addr) (pc : s.pc = base + 628#64) :
    call.step s = {(s.put 1#5 (continueAt base)) with pc := multiplyBase base} := by
  simp [call, Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, pc,
    continueAt, multiplyBase, riscvMulDelta, riscvCallOffset, BitVec.add_assoc]

structure CallReady {base : Addr} (c : Invocation base) : Prop where
  pc : (called c.cpu).pc = multiplyBase base
  sp : (called c.cpu).reg 2#5 = frameBase c.cpu
  link : (called c.cpu).reg 1#5 = continueAt base
  dst : (called c.cpu).reg 12#5 = (outputRegion c.cpu).base
  left : (called c.cpu).reg 10#5 = frameBase c.cpu
  right : (called c.cpu).reg 11#5 = (radixRegion base).base
  memory : (called c.cpu).mem = writeWords (frameMemory c.cpu) (frameBase c.cpu)
    (nthWord (reverseWords (readLimbs c.cpu.mem (c.cpu.reg 10#5)))) 6

attribute [local irreducible] decided

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3500000 in
theorem call_ready {base : Addr} (c : Invocation base) (valid : c.valid) : CallReady c := by
  have jump : called c.cpu = {((prepared c.cpu).put 1#5 (continueAt base)) with pc := multiplyBase base} :=
    call_effect _ _ (prepared_pc c valid)
  constructor <;> rw [jump]
  · simpa (config := {decide := true}) [prepared, setupState, CPU.reg, CPU.put] using decision_stack c.cpu
  · simp (config := {decide := true}) [CPU.reg, CPU.put]
  · simpa (config := {decide := true}) [prepared, setupState, outputRegion, CPU.reg, CPU.put] using decision_destination c.cpu
  · simpa (config := {decide := true}) [prepared, setupState, CPU.reg, CPU.put] using decision_stack c.cpu
  · simpa (config := {decide := true}) [prepared, setupState, CPU.reg, CPU.put] using decision_radix c
  · change writeWords (decided c.cpu).mem ((decided c.cpu).reg 2#5) (nthWord (inputRegs (decided c.cpu))) 6 = _
    rw [decision_memory, decision_stack, decision_words c]

end Crypto.BlsFpFromBytes.StandardRISCV64
