import Proofs.KzgFrFromBytes.RISCVChoice

namespace Crypto.Kzg.FrFromBytes.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Reg)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.X25519.Add.RISCV64 (scalar)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.Kzg.FrFromDigest.RISCV64 (inputWord frameMemory frameBase framed)

def setupState (s : CPU) : CPU :=
  {(((s.put 10#5 (s.reg 9#5)).put 11#5 (s.reg 2#5)).put 12#5 (s.reg 29#5 + 72#64)) with
    pc := s.pc + 16#64
    mem := writeWords s.mem (s.reg 2#5) (inputWord (inputRegs s)) 4}

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3500000 in
theorem setup_effect (s : CPU) : execute validSetup s = setupState s := by
  simp (config := {decide := true}) [validSetup, execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.store,
    setupState, inputWord, inputRegs, CPU.reg, CPU.advance, CPU.put, CPU.write, writeWords, BitVec.add_assoc]

theorem decision_stack (s : CPU) : (decided s).reg 2#5 = frameBase s := by
  rw [decision_reg _ _ (by decide) (by decide) (by decide) (by decide),
    located_reg _ _ (by decide) (by decide), loaded_reg _ _ (by decide +kernel)]
  simp (config := {decide := true}) [savedDestination, framed, CPU.reg, CPU.put]

theorem decision_destination (s : CPU) : (decided s).reg 9#5 = s.reg 10#5 := by
  rw [decision_reg _ _ (by decide) (by decide) (by decide) (by decide),
    located_reg _ _ (by decide) (by decide), loaded_reg _ _ (by decide +kernel)]
  simp (config := {decide := true}) [savedDestination, CPU.reg, CPU.put]

theorem decision_words {base : Addr} (c : Invocation base) :
    inputRegs (decided c.cpu) = FrFromDigest.digestWords c.cpu.mem (c.cpu.reg 11#5) := by
  have reg (r : Reg) (good : r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15) :
      (decided c.cpu).reg r = (located c.cpu).reg r := by
    rcases good with rfl | rfl | rfl | rfl <;> exact decision_reg _ _ (by decide) (by decide) (by decide) (by decide)
  rw [← input_preserved c, ← located_words]
  unfold inputRegs
  rw [reg 12 (.inl rfl), reg 13 (.inr (.inl rfl)), reg 14 (.inr (.inr (.inl rfl))),
    reg 15 (.inr (.inr (.inr rfl)))]

theorem decision_radix {base : Addr} (c : Invocation base) :
    (decided c.cpu).reg 29#5 + 72#64 = (radixRegion base).base := by
  rw [decision_reg _ _ (by decide) (by decide) (by decide) (by decide), located_pool, c.pc, modulusAt,
    BitVec.add_assoc]
  rfl

def prepared (s : CPU) : CPU := setupState (decided s)
def called (s : CPU) : CPU := call.step (prepared s)
def continueAt (base : Addr) : Addr := base + 440#64

theorem prepared_pc {base : Addr} (c : Invocation base) (valid : c.valid) :
    (prepared c.cpu).pc = base + 436#64 := by
  change (decided c.cpu).pc + 16#64 = _
  rw [decision_pc, if_pos valid, BitVec.add_assoc]; rfl

theorem call_effect (s : CPU) (base : Addr) (pc : s.pc = base + 436#64) :
    call.step s = {(s.put 1#5 (continueAt base)) with pc := multiplyBase base} := by
  simp [call, Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, pc,
    continueAt, multiplyBase, riscvFrMulDelta, riscvCallOffset, BitVec.add_assoc]

structure CallReady {base : Addr} (c : Invocation base) : Prop where
  pc : (called c.cpu).pc = multiplyBase base
  sp : (called c.cpu).reg 2#5 = frameBase c.cpu
  link : (called c.cpu).reg 1#5 = continueAt base
  dst : (called c.cpu).reg 10#5 = (outputRegion c.cpu).base
  left : (called c.cpu).reg 11#5 = frameBase c.cpu
  right : (called c.cpu).reg 12#5 = (radixRegion base).base
  memory : (called c.cpu).mem = writeWords (frameMemory c.cpu) (frameBase c.cpu)
    (inputWord (FrFromDigest.digestWords c.cpu.mem (c.cpu.reg 11#5))) 4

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
  · change writeWords (decided c.cpu).mem ((decided c.cpu).reg 2#5) (inputWord (inputRegs (decided c.cpu))) 4 = _
    rw [decision_memory, decision_stack, decision_words c]

end Crypto.Kzg.FrFromBytes.RISCV64
