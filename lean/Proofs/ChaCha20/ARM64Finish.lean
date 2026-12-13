import Proofs.ChaCha20.ARM64Initialize
import Proofs.ChaCha20.BlockMemory

namespace Crypto.ChaCha20.ARM64

open Crypto.ARM64.Imported
open EthLib.Cryptography.ChaCha20Poly1305 (State)

private def add32 (dst src : Arm64.Reg) : Arm64.Instr :=
  .addSubShift .W32 .ADD dst dst src .LSL 0

private def constantAdd (dst : Arm64.Reg) (low high : BitVec 16) : List Arm64.Instr :=
  [.moveWide .W32 .MOVZ .x17 low 0, .moveWide .W32 .MOVK .x17 high 16, add32 dst .x17]

private def loadAdd (ptr dst : Arm64.Reg) (off : Address) : List Arm64.Instr :=
  [.ldr .W32 .W32 false .x17 (.Offset ptr off), add32 dst .x17]

def feedCode : List Arm64.Instr :=
  constantAdd .x0 0x7865 0x6170 ++ constantAdd .x1 0x646e 0x3320 ++
  constantAdd .x2 0x2d32 0x7962 ++ constantAdd .x3 0x6574 0x6b20 ++
  [.ldr .W64 .X64 false .x16 (.Offset .sp 0)] ++
  loadAdd .x16 .x4 0 ++ loadAdd .x16 .x5 4 ++ loadAdd .x16 .x6 8 ++ loadAdd .x16 .x7 12 ++
  loadAdd .x16 .x8 16 ++ loadAdd .x16 .x9 20 ++ loadAdd .x16 .x10 24 ++ loadAdd .x16 .x11 28 ++
  [.ldr .W64 .X64 false .x16 (.Offset .sp 8)] ++ loadAdd .x16 .x12 0 ++
  [
   .ldr .W64 .X64 false .x16 (.Offset .sp 16)] ++
  loadAdd .x16 .x13 0 ++ loadAdd .x16 .x14 4 ++ loadAdd .x16 .x15 8 ++
  [.ldr .W64 .X64 false .x16 (.Offset .sp 24)]

def feedStart : Nat := 0x1dc

def storeStart : Nat := 0x27c

def storePair (i : Fin 8) : Arm64.Instr :=
  .stp .W32 (.gpr (BitVec.ofNat 5 (2 * i.val))) (.gpr (BitVec.ofNat 5 (2 * i.val + 1)))
    (.Offset .x16 (BitVec.ofNat 64 (8 * i.val)))

def storesCode : List Arm64.Instr := (List.finRange 8).map storePair

def returnCode : List Arm64.Instr :=
  [.moveWide .W64 .MOVZ .x0 0 0, .addSubImm .W64 .ADD .sp .sp 32#12 false, .ret .lr]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 9000000 in
theorem finish_decoded :
    (blockInstructions.drop (feedStart / 4)).mapM decodeChunk =
      some (feedCode ++ storesCode ++ returnCode) := by decide +kernel

def savedKey (cpu : Arm64.State) : Address := cpu.mem.read64 cpu.sp
def savedCounterAddress (cpu : Arm64.State) : Address := cpu.mem.read64 (cpu.sp + 8#64)
def savedCounter (cpu : Arm64.State) : BitVec 32 := cpu.mem.read32 (savedCounterAddress cpu)
def savedNonce (cpu : Arm64.State) : Address := cpu.mem.read64 (cpu.sp + 16#64)
def savedOutput (cpu : Arm64.State) : Address := cpu.mem.read64 (cpu.sp + 24#64)

set_option maxRecDepth 12288 in
set_option maxHeartbeats 12000000 in
theorem feed_effect (cpu : Arm64.State)
    (aligned : cpu.spAligned = true)
    (stackReads : ∀ i < 4, cpu.mem.canRead (cpu.sp + BitVec.ofNat 64 (8 * i)) 8 = true)
    (keyReads : ∀ i < 8, cpu.mem.canRead (wordAddress (savedKey cpu) i) 4 = true)
    (counterRead : cpu.mem.canRead (savedCounterAddress cpu) 4 = true)
    (nonceReads : ∀ i < 3, cpu.mem.canRead (wordAddress (savedNonce cpu) i) 4 = true) :
    let out := runDecoded feedCode cpu
    readWords out =
      Vector.zipWith (· + ·) (readWords cpu)
        (readInitialWords cpu.mem (savedKey cpu) (savedNonce cpu) (savedCounter cpu)) ∧
    stable out = stable cpu ∧ nonvolatile out = nonvolatile cpu ∧
    out.readReg64 .x16 = savedOutput cpu ∧ out.pc = cpu.pc + 160#64 := by
  have s0 := stackReads 0 (by decide)
  have s1 := stackReads 1 (by decide)
  have s2 := stackReads 2 (by decide)
  have s3 := stackReads 3 (by decide)
  have k0 := keyReads 0 (by decide)
  have k1 := keyReads 1 (by decide)
  have k2 := keyReads 2 (by decide)
  have k3 := keyReads 3 (by decide)
  have k4 := keyReads 4 (by decide)
  have k5 := keyReads 5 (by decide)
  have k6 := keyReads 6 (by decide)
  have k7 := keyReads 7 (by decide)
  have n0 := nonceReads 0 (by decide)
  have n1 := nonceReads 1 (by decide)
  have n2 := nonceReads 2 (by decide)
  simp only [savedKey, savedCounterAddress, savedNonce, wordAddress, Nat.reduceMul, BitVec.add_zero] at s0 s1 s2 s3 k0 k1 k2 k3 k4 k5 k6 k7 counterRead n0 n1 n2
  simp (config := { decide := true }) [feedCode, runDecoded, constantAdd, loadAdd, add32,
    Arm64.execInstWithSvc, Arm64.execLdr, Arm64.evalAddSub, addWithCarry32_add,
    Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg, Arm64.checkRegSPAligned, Arm64.evalAddrMode,
    Arm64.Memory.readSized, Arm64.State.writeReg, Arm64.State.readReg, Arm64.State.readReg32,
    Arm64.shiftVal, Arm64.shift32, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2, Arm64.Reg.x3,
    Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6, Arm64.Reg.x7, Arm64.Reg.x8, Arm64.Reg.x9,
    Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x13, Arm64.Reg.x14, Arm64.Reg.x15,
    Arm64.Reg.x16, Arm64.Reg.x17, savedOutput, BitVec.truncate_eq_setWidth, BitVec.add_assoc,
    aligned, s0, s1, s2, s3, k0, k1, k2, k3, k4, k5, k6, k7, counterRead, n0, n1, n2]
  all_goals
    first
    | rfl
    | apply Vector.ext
      intro i hi
      have indices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
          i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
      rcases indices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (config := { decide := true }) [readWords, readInitialWords, slotReg, savedKey,
          savedNonce, savedCounter, savedCounterAddress, Arm64.State.readReg32, Vector.getElem_zipWith,
          BitVec.truncate_eq_setWidth, Arm64.Reg.x16] <;> rfl

def outputWord (cpu : Arm64.State) (i : Nat) : BitVec 32 :=
  cpu.readReg32 (.gpr (BitVec.ofNat 5 i))

def outputMemory (cpu : Arm64.State) (n : Nat) : Arm64.Memory :=
  storeWords (cpu.readReg64 .x16) (outputWord cpu) cpu.mem n

private theorem stores_effect_prefix (cpu : Arm64.State) (n : Nat) (bounded : n ≤ 8)
    (out : Address) (pointer : cpu.readReg64 .x16 = out)
    (grant : ∀ i < 16, cpu.mem.canWrite (wordAddress out i) 4 = true) :
    runDecoded (storesCode.take n) cpu =
      (cpu.setMem (outputMemory cpu (2 * n))).setPC (cpu.pc + BitVec.ofNat 64 (4 * n)) := by
  induction n with
  | zero =>
    cases cpu
    simp [outputMemory, storeWords, runDecoded, Arm64.State.setMem, Arm64.State.setPC]
  | succ n ih =>
    have inside : n < 8 := by omega
    let i : Fin 8 := ⟨n, inside⟩
    have count : storesCode.length = 8 := by decide +kernel
    have nextCode : storesCode.take (n + 1) = storesCode.take n ++ [storePair i] := by
      rw [List.take_succ_eq_append_getElem (by rw [count]; omega)]
      simp [storesCode, i]
    rw [nextCode]
    have appendStep (code : List Arm64.Instr) (s : Arm64.State) (inst : Arm64.Instr) :
        runDecoded (code ++ [inst]) s = execute inst (runDecoded code s) := by
      induction code generalizing s with
      | nil => rfl
      | cons instruction rest ih => exact ih (execute instruction s)
    rw [appendStep, ih (by omega)]
    let mid := (cpu.setMem (outputMemory cpu (2 * n))).setPC (cpu.pc + BitVec.ofNat 64 (4 * n))
    have w0 := grant (2 * n) (by omega)
    have w1 := grant (2 * n + 1) (by omega)
    have base0 : out + BitVec.ofNat 64 (8 * n) = wordAddress out (2 * n) := by
      simp only [wordAddress]
      congr 2
      omega
    have base1 : wordAddress out (2 * n) + 4#64 = wordAddress out (2 * n + 1) := by
      simp [wordAddress, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]
    have effect : execute (storePair i) mid =
        (mid.setMem ((mid.mem.write32 (wordAddress out (2 * n)) (outputWord cpu (2 * n))).write32
          (wordAddress out (2 * n + 1)) (outputWord cpu (2 * n + 1)))).advancePC := by
      simp [execute, storePair, Arm64.execInstWithSvc, Arm64.execStp, Arm64.checkAddrSPAligned,
        Arm64.AddrMode.baseReg, Arm64.checkRegSPAligned, Arm64.evalAddrMode, Arm64.Memory.writeSized,
        Arm64.State.readReg32, Arm64.Reg.x16, outputWord, i, mid, outputMemory, pointer, base0, base1, w0, w1]
    change execute (storePair i) mid = _
    rw [effect]
    have steps : 2 * (n + 1) = 2 * n + 1 + 1 := by omega
    simp only [steps, outputMemory, storeWords, ← pointer]
    simp only [mid, pc_set_pc, mem_set_mem, pc_set_mem, pc_advance]
    have inc : BitVec.ofNat 64 (4 * (n + 1)) = BitVec.ofNat 64 (4 * n) + 4#64 := by
      rw [Nat.mul_succ, BitVec.ofNat_add]
    rw [inc, ← BitVec.add_assoc]
    cases cpu
    rfl

theorem stores_effect (cpu : Arm64.State)
    (grant : ∀ i < 16, cpu.mem.canWrite (wordAddress (cpu.readReg64 .x16) i) 4 = true) :
    runDecoded storesCode cpu = (cpu.setMem (outputMemory cpu 16)).setPC (cpu.pc + 32#64) := by
  have takeAll : storesCode.take 8 = storesCode := by decide +kernel
  rw [← takeAll]
  exact stores_effect_prefix cpu 8 (by decide) _ rfl grant

theorem return_effect (cpu : Arm64.State) :
    runDecoded returnCode cpu = ((cpu.writeReg64 .x0 0#64).writeReg64 .sp (cpu.sp + 32#64)).setPC (cpu.readReg64 .lr) := by
  simp [returnCode, runDecoded, Arm64.execInstWithSvc, Arm64.evalAddSub, Arm64.State.readReg,
    Arm64.State.writeReg, addWithCarry64_add, Arm64.Reg.lr]
  cases cpu
  rfl

end Crypto.ChaCha20.ARM64
