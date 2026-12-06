import Proofs.AES128GCMAD.RISCVExpansion
import Proofs.AES128GCMAE.ARMCounterLayout

namespace Crypto.AES128GCMAD.RISCV64

open Crypto.AES128GCMAE.RISCV64 (wrapperPC wrapper_pc_plus wrapperStack wrapperSavedMemory)
open Crypto.RISCV64 (Addr CPU Reg)
open Crypto.AES128CTR.RISCV64 (Op runDecoded run_append encryptPC)

def scalar (op : Crypto.RISCV64.Op) (width : Nat) : Op := .core (Crypto.Poly1305.RISCV64.scalar op width)
def jal (offset : Addr) : Op := .core (.core (.core (.jal 1 offset)))
def upper (reg : Reg) (value : Addr) : Op := .core (.core (.core (.lui reg value)))

def clearInitial : List Op :=
  scalar (.addi 5 2 704) 4 :: (List.range 8).map fun i => scalar (.store .double 0 5 (BitVec.ofNat 64 (8 * i))) 4

def loadIv : List Op := [scalar (.load .double 6 18 0) 4, .loadUnsignedWord 7 18 8]

def setJ0 : List Op :=
  [scalar (.store .double 6 5 16) 4, scalar (.store .word 7 5 24) 4,
    upper 28 0x01000000, scalar (.store .word 28 5 28) 4]

def setCounter : List Op :=
  [scalar (.addi 29 2 800) 4, scalar (.store .double 6 29 0) 4,
    scalar (.store .word 7 29 8) 4, upper 28 0x02000000, scalar (.store .word 28 29 12) 4]

def setAccumulator : List Op := [scalar (.addi 29 2 768) 4, scalar (.store .double 0 29 0) 4, scalar (.store .double 0 29 8) 4]

def encryptArguments : List Op := [scalar (.add 10 0 2) 2, scalar (.addi 11 2 704) 2, jal 0x4f2]

def initialArgs : List Op := (((clearInitial ++ loadIv) ++ setJ0) ++ setCounter) ++ setAccumulator ++ encryptArguments

set_option maxRecDepth 11000 in
theorem rv_initial_code : checkFragment 0x6e initialArgs = true := by decide +kernel

private theorem zero (s : CPU) : s.reg 0#5 = 0#64 := rfl

attribute [local irreducible] Arm64.Memory.write64 Arm64.Memory.write32 Arm64.Memory.read64 Arm64.Memory.read32

def clearedMem (s : CPU) : Arm64.Memory :=
  (List.range 8).foldl (fun m i => m.write64 (s.reg 2#5 + BitVec.ofNat 64 (704 + 8 * i)) 0) s.mem

private theorem clear_initial_fold (s : CPU) (list : List Nat) :
    runDecoded (list.map fun i => scalar (.store .double 0 5 (BitVec.ofNat 64 (8 * i))) 4) s =
      (s.advance (4 * list.length)).write (list.foldl
        (fun m i => m.write64 (s.reg 5#5 + BitVec.ofNat 64 (8 * i)) 0) s.mem) := by
  induction list generalizing s with
  | nil => cases s; simp [runDecoded, CPU.advance, CPU.write]
  | cons i rest ih =>
    simp only [List.map_cons, runDecoded, List.foldl_cons]
    have write : (scalar (.store .double 0 5 (BitVec.ofNat 64 (8 * i))) 4).step s =
      (s.advance 4).write (s.mem.write64 (s.reg 5#5 + BitVec.ofNat 64 (8 * i)) 0) := by
      simp [scalar, Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
        Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
        Crypto.RISCV64.Width.store, zero]
    change runDecoded (rest.map _) ((scalar (.store .double 0 5 (BitVec.ofNat 64 (8 * i))) 4).step s) = _
    rw [write, ih]
    simp only [Crypto.RISCV64.reg_write, Crypto.RISCV64.reg_advance, Crypto.RISCV64.memory_write, List.length_cons,
      Nat.mul_succ, BitVec.ofNat_add]
    simp only [CPU.write, CPU.advance, BitVec.ofNat_add, BitVec.add_assoc]
    rw [BitVec.add_comm 4#64 (BitVec.ofNat 64 (4 * rest.length))]

set_option maxRecDepth 11000 in
set_option maxHeartbeats 3600000 in
theorem clear_initial_effect (s : CPU) :
    runDecoded clearInitial s = (((s.advance 36).put 5 (s.reg 2#5 + 704#64)).write (clearedMem s)) := by
  unfold clearInitial
  simp only [runDecoded, List.foldl_cons]
  change runDecoded ((List.range 8).map fun i => scalar (.store .double 0 5 (BitVec.ofNat 64 (8 * i))) 4)
    ((scalar (.addi 5 2 704) 4).step s) = _
  rw [clear_initial_fold]
  have add : (scalar (.addi 5 2 704) 4).step s = (s.advance 4).put 5 (s.reg 2#5 + 704#64) := rfl
  rw [add]
  simp (config := {decide := true}) only [Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, if_false, if_true,
    Crypto.RISCV64.memory_put, Crypto.RISCV64.memory_advance]
  unfold clearedMem
  simp only [BitVec.ofNat_add, BitVec.add_assoc, List.length_range, CPU.advance, CPU.put, CPU.write]
  rfl

def storeIv (m : Arm64.Memory) (p : Addr) (first : Addr) (last tail : BitVec 32) : Arm64.Memory :=
  ((m.write64 p first).write32 (p + 8#64) last).write32 (p + 12#64) tail

def initialMemory (s : CPU) : Arm64.Memory :=
  let cleared := clearedMem s
  let h := cleared.read64 (s.reg 18#5)
  let l := cleared.read32 (s.reg 18#5 + 8#64)
  let sp := s.reg 2#5
  let nonce := storeIv cleared (sp + 720#64) h l 0x01000000#32
  let nonceCounter := storeIv nonce (sp + 800#64) h l 0x02000000#32
  (nonceCounter.write64 (sp + 768#64) 0).write64 (sp + 776#64) 0

structure InitialPlacement (s out : CPU) : Prop where
  pc : out.pc = s.pc + 0x552#64
  link : out.reg 1#5 = s.pc + 100#64
  schedule : out.reg 10#5 = s.reg 2#5
  blocks : out.reg 11#5 = s.reg 2#5 + 704#64
  stack : out.reg 2#5 = s.reg 2#5
  memory : out.mem = initialMemory s
  work : ∀ r ∈ ([9#5, 18#5, 19#5, 20#5, 21#5, 22#5] : List Reg), out.reg r = s.reg r

private def initValues : List Op := ((loadIv ++ setJ0) ++ setCounter) ++ setAccumulator

private theorem groups : initialArgs = clearInitial ++ initValues ++ encryptArguments := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3600000 in
private theorem init_values_effect (s : CPU) (scratch : s.reg 5#5 = s.reg 2#5 + 704#64) :
    let sp := s.reg 2#5
    let first := s.mem.read64 (s.reg 18#5)
    let last := s.mem.read32 (s.reg 18#5 + 8#64)
    let nonce := storeIv s.mem (sp + 720#64) first last 0x01000000#32
    let counter := storeIv nonce (sp + 800#64) first last 0x02000000#32
    let saved := (counter.write64 (sp + 768#64) 0).write64 (sp + 776#64) 0
    runDecoded initValues s =
      (((((((s.advance 56).put 6 first).put 7 (last.zeroExtend 64)).put 28 0x01000000).put 29 (sp + 800#64)).put 28
        0x02000000).put 29 (sp + 768#64)).write saved := by
  simp only [initValues, loadIv, setJ0, setCounter, setAccumulator, runDecoded, List.append_assoc, List.cons_append,
    List.nil_append, List.foldl_cons, List.foldl_nil]
  simp (config := {decide := true}) only [scalar, upper, Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.store, Crypto.RISCV64.Width.load,
    Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, Crypto.RISCV64.reg_write, zero, Crypto.RISCV64.memory_put,
    Crypto.RISCV64.memory_write, Crypto.RISCV64.memory_advance, Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance,
    BitVec.add_assoc, BitVec.add_zero, BitVec.zero_add, BitVec.reduceAdd, scratch, storeIv, BitVec.setWidth_setWidth, if_false, if_true]
  have savedAddress : s.reg 5 = s.reg 2 + 704 := scratch
  simp only [CPU.advance, CPU.put, CPU.write, savedAddress, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero, if_false, if_true]
  have addr : s.reg 18 + (0 : Addr) = s.reg 18 := BitVec.add_zero _
  rw [addr, BitVec.setWidth_eq]
  rfl

private theorem initial_call_shape (s : CPU) : runDecoded encryptArguments s =
    (((s.advance 0x4f6).put 10 (s.reg 2#5)).put 11 (s.reg 2#5 + 704#64)).put 1 (s.pc + 8#64) := by
  simp (config := {decide := true}) [encryptArguments, runDecoded, scalar, jal, Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, CPU.advance, CPU.put, CPU.reg, BitVec.add_assoc]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3600000 in
theorem initial_arguments_effect (s : CPU) : InitialPlacement s (runDecoded initialArgs s) := by
  have scratch : (runDecoded clearInitial s).reg 5#5 = (runDecoded clearInitial s).reg 2#5 + 704#64 := by
    rw [clear_initial_effect]
    simp (config := {decide := true}) only [Crypto.RISCV64.reg_write, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, if_false, if_true]
  rw [groups, run_append, run_append, initial_call_shape, init_values_effect _ scratch, clear_initial_effect]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp (config := {decide := true}) only [Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, Crypto.RISCV64.reg_write,
      Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance, Crypto.RISCV64.pc_write, Crypto.RISCV64.memory_put,
      Crypto.RISCV64.memory_write, Crypto.RISCV64.memory_advance, if_false, if_true, BitVec.add_assoc, BitVec.reduceAdd,
      initialMemory, storeIv]
  intro r member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (config := {decide := true}) only [Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, Crypto.RISCV64.reg_write, if_false]

end Crypto.AES128GCMAD.RISCV64
