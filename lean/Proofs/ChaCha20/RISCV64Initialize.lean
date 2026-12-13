import Proofs.ChaCha20.KernelBV
import Proofs.ChaCha20.RISCV64Loop
import Proofs.ChaCha20.BlockMemory
import Proofs.Keccak256.WordFrame

namespace Crypto.ChaCha20.RISCV64

open Crypto.RISCV64 (Addr Reg CPU Instruction)
open Crypto.HMACSHA256.ARM64 (writeWords)
open EthLib.Cryptography.ChaCha20Poly1305 (State)

def execute (code : List Op) (cpu : CPU) : CPU := code.foldl (fun s i => i.step s) cpu

private def scalar (op : Crypto.RISCV64.Op) (n : Nat) : Op := .core (.scalar ⟨op, n⟩)

def stackWord (i : Nat) : Reg := slotReg (Fin.ofNat 16 i)

def saveSlot (i : Nat) : Op :=
  scalar (.store .double (stackWord i) 2#5 (BitVec.ofNat 64 (8 * i))) 2

def saveCode : List Op :=
  scalar (.addi 2#5 2#5 (-96#64)) 2 :: (List.range 12).map saveSlot

private def constantOps (dst : Reg) (high low : Addr) : List Op :=
  [.core (.lui dst high), scalar (.addi dst dst low) 4]

def keyReg : Reg := 10#5
def nonceReg : Reg := 12#5
def counterReg : Reg := 11#5
def outputReg : Reg := 13#5

inductive Load where
  | constant (dst : Reg) (high low : Addr)
  | word (dst base : Reg) (off : Addr) (width : Nat)
  | move (dst src : Reg)
  | immediate (dst : Reg) (imm : Addr)
  deriving DecidableEq

def Load.destination : Load → Reg
  | .constant dst .. | .word dst .. | .move dst .. | .immediate dst .. => dst

def Load.bytes : Load → Nat
  | .constant .. => 8
  | .word _ _ _ width => width
  | .move .. | .immediate .. => 2

def Load.instructions : Load → List Op
  | .constant dst high low => constantOps dst high low
  | .word dst base off width => [scalar (.load .word dst base off) width]
  | .move dst src => [scalar (.add dst 0#5 src) 2]
  | .immediate dst imm => [scalar (.addi dst 0#5 imm) 2]

def Load.value (cpu : CPU) : Load → Addr
  | .constant _ high low => high + low
  | .word _ base off _ => (cpu.mem.read32 (cpu.reg base + off)).signExtend 64
  | .move _ src => cpu.reg src
  | .immediate _ imm => imm

def Load.sources : Load → List Reg
  | .word _ base .. | .move _ base => [base]
  | _ => []

def setup : List Load :=
  [.constant 8#5 0x61708000#64 (-1947#64), .constant 9#5 0x33206000#64 0x46e#64,
   .constant 18#5 0x79623000#64 (-718#64), .constant 19#5 0x6b206000#64 0x574#64] ++
  (List.range 8).map (fun i => .word (slotReg (Fin.ofNat 16 (i + 4))) keyReg
    (BitVec.ofNat 64 (4 * i)) 4) ++
  [.word 14#5 counterReg 0#64 2, .word 15#5 nonceReg 0#64 2, .word 16#5 nonceReg 4#64 4,
   .word 17#5 nonceReg 8#64 4, .immediate 6#5 10#64]

def loadCode : List Op := setup.flatMap Load.instructions

set_option maxRecDepth 32768 in
set_option maxHeartbeats 24000000 in
theorem initialize_decoded :
    (blockCode.map fun sites => (sites.filter fun (off, _) => off < roundStart).map Prod.snd) =
      some (saveCode ++ loadCode) := by decide +kernel

def frameBase (cpu : CPU) : Addr := cpu.reg 2#5 - 96#64

def savedMemory (cpu : CPU) : Arm64.Memory :=
  writeWords cpu.mem (frameBase cpu) (fun i => cpu.reg (stackWord i)) 12

private theorem saveSlot_effect (cpu : CPU) (i : Nat) :
    (saveSlot i).step cpu = (cpu.advance 2).write
      (cpu.mem.write64 (cpu.reg 2#5 + BitVec.ofNat 64 (8 * i)) (cpu.reg (stackWord i))) := rfl

private theorem spill_words (n : Nat) (cpu : CPU) :
    execute ((List.range n).map saveSlot) cpu =
      { cpu with
        pc := cpu.pc + BitVec.ofNat 64 (2 * n)
        mem := writeWords cpu.mem (cpu.reg 2#5) (fun i => cpu.reg (stackWord i)) n} := by
  induction n with
  | zero =>
    simp [execute, writeWords]
  | succ n ih =>
    have expand : execute ((List.range (n + 1)).map saveSlot) cpu =
        (saveSlot n).step (execute ((List.range n).map saveSlot) cpu) := by
      simp [execute, List.range_succ, List.foldl_append]
    rw [expand, ih, saveSlot_effect]
    have regsSame (r : Reg) :
        ({ cpu with
          pc := cpu.pc + BitVec.ofNat 64 (2 * n)
          mem := writeWords cpu.mem (cpu.reg 2#5) (fun i => cpu.reg (stackWord i)) n} : CPU).reg r =
            cpu.reg r := by cases cpu; rfl
    simp [CPU.advance, CPU.write, writeWords, regsSame, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]

private theorem savedRegister_nonstack : ∀ i : Fin 12, stackWord i.val ≠ 2#5 := by
  decide +kernel

set_option maxHeartbeats 1200000 in
theorem save_effect (cpu : CPU) :
    execute saveCode cpu =
      {cpu.put 2#5 (frameBase cpu) with pc := cpu.pc + 26#64, mem := savedMemory cpu} := by
  let after := (cpu.advance 2).put 2#5 (frameBase cpu)
  have reserve : (scalar (.addi 2#5 2#5 (-96#64)) 2).step cpu = after := by
    simp [scalar, Op.step, HMACSHA256.RISCV64.Op.step, Instruction.step,
      after, frameBase, BitVec.sub_eq_add_neg]
  simp only [saveCode, execute, List.foldl_cons]
  change execute ((List.range 12).map saveSlot) ((scalar (.addi 2#5 2#5 (-96#64)) 2).step cpu) = _
  rw [reserve, spill_words]
  have regs (i : Nat) (hi : i < 12) : after.reg (stackWord i) = cpu.reg (stackWord i) := by
    change ((cpu.advance 2).put 2#5 (frameBase cpu)).reg (stackWord i) = _
    rw [Crypto.RISCV64.reg_put, if_neg (savedRegister_nonstack ⟨i, hi⟩), Crypto.RISCV64.reg_advance]
    split
    · rename_i z
      rw [z, Crypto.RISCV64.CPU.reg]
      rfl
    · rfl
  have stack : after.reg 2#5 = frameBase cpu := by simp (config := { decide := true }) [after]
  have memory : writeWords after.mem (after.reg 2#5) (fun i => after.reg (stackWord i)) 12 =
      savedMemory cpu := by
    rw [stack, show after.mem = cpu.mem from rfl, savedMemory]
    exact Crypto.Keccak256.writeWords_congr _ _ _ _ _ regs
  rw [memory]
  simp [after, CPU.advance, CPU.put, BitVec.add_assoc]

theorem load_step (op : Load) (cpu : CPU) (ne : op.destination ≠ 0#5) :
    execute op.instructions cpu = (cpu.advance op.bytes).put op.destination (op.value cpu) := by
  cases op with
  | constant dst high low =>
    have nz : dst ≠ 0 := ne
    have register : ((cpu.advance 4).put dst high).reg dst = high := by
      rw [Crypto.RISCV64.reg_put, if_neg nz, if_pos rfl]
    simp [Load.instructions, constantOps, execute, scalar, Op.step, HMACSHA256.RISCV64.Op.step,
      Instruction.step, register, Load.bytes, Load.destination, Load.value]
    cases cpu <;> simp [CPU.advance, CPU.put, Vector.set_set, BitVec.add_assoc]
  | word dst base off width => rfl
  | move dst src =>
    have zero : cpu.reg 0#5 = 0#64 := by simp [Crypto.RISCV64.CPU.reg]
    simp [Load.instructions, execute, scalar, Op.step, HMACSHA256.RISCV64.Op.step,
      Instruction.step, zero, Load.bytes, Load.destination, Load.value]
  | immediate dst imm =>
    have zero : cpu.reg 0#5 = 0#64 := by simp [Crypto.RISCV64.CPU.reg]
    simp [Load.instructions, execute, scalar, Op.step, HMACSHA256.RISCV64.Op.step,
      Instruction.step, zero, Load.bytes, Load.destination, Load.value]

def loadBank (input : CPU) (registers : Reg → Addr) (op : Load) : Reg → Addr :=
  fun r => if r = op.destination then op.value input else registers r

def supported (ops : List Load) : Prop :=
  (∀ op ∈ ops, op.destination ≠ 0#5) ∧
    ∀ op ∈ ops, ∀ source ∈ op.sources, ∀ writer ∈ ops, source ≠ writer.destination

private theorem setup_supported :
    (setup.all fun op => decide (op.destination ≠ 0#5)) = true ∧
    (setup.all fun op => op.sources.all fun r =>
      setup.all fun other => decide (r ≠ other.destination)) = true := by
  decide +kernel

private theorem setup_valid : supported setup := by
  refine ⟨?_, ?_⟩
  · intro op mem
    exact of_decide_eq_true (List.all_eq_true.mp setup_supported.1 op mem)
  · intro op mem r src writer w
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp setup_supported.2 op mem) r src) writer w)

private theorem value_stable (op : Load) {a b : CPU} (memory : a.mem = b.mem)
    (regs : ∀ r ∈ op.sources, a.reg r = b.reg r) : op.value a = op.value b := by
  cases op <;> simp [Load.value, Load.sources] at *
  · rw [memory, regs]
  · exact regs

private theorem load_bank (a b : CPU) (ops : List Load)
    (supportedCode : supported ops) (memory : b.mem = a.mem)
    (same : ∀ op ∈ ops, ∀ r ∈ op.sources, b.reg r = a.reg r) :
    let out := execute (ops.flatMap Load.instructions) b
    (∀ r, out.reg r = ops.foldl (loadBank a) b.reg r) ∧
    out.mem = b.mem ∧ out.pc = b.pc + BitVec.ofNat 64 ((ops.map Load.bytes).sum) := by
  induction ops generalizing b with
  | nil => simp [execute]
  | cons op tail ih =>
    let mid := execute op.instructions b
    have one : mid = (b.advance op.bytes).put op.destination (op.value b) :=
      load_step op b (supportedCode.1 op (by simp))
    have got := value_stable op memory (same op (by simp))
    have reg (r : Reg) : mid.reg r = loadBank a b.reg op r := by
      rw [one, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, loadBank, got]
      by_cases zero : r = 0
      · subst r
        have nd := supportedCode.1 op (by simp)
        rw [if_pos rfl]
        change 0#64 = if (0#5 : Reg) = op.destination then op.value a else b.reg 0#5
        rw [if_neg nd.symm]
        simp [Crypto.RISCV64.CPU.reg]
      · rw [if_neg zero]
    have keep : mid.mem = b.mem := by simp [one]
    have cont : supported tail := by
      exact ⟨fun i h => supportedCode.1 i (by simp [h]),
        fun i h r j w k => supportedCode.2 i (by simp [h]) r j w (by simp [k])⟩
    have next (i : Load) (h : i ∈ tail) (r : Reg) (hi : r ∈ i.sources) :
        mid.reg r = a.reg r := by
      rw [reg, loadBank, if_neg (supportedCode.2 i (by simp [h]) r hi op (by simp))]
      exact same i (by simp [h]) r hi
    have report := ih mid cont (keep.trans memory) next
    have bank : mid.reg = loadBank a b.reg op := funext reg
    simp only [execute, List.flatMap_cons, List.foldl_append, List.foldl_cons, List.map_cons,
      List.sum_cons, BitVec.ofNat_add, ← BitVec.add_assoc]
    refine ⟨fun r => (report.1 r).trans (by rw [bank]), report.2.1.trans keep, ?_⟩
    change (execute (tail.flatMap Load.instructions) mid).pc = _
    rw [report.2.2, one, Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance]

private theorem read_low (w : BitVec 32) : (w.signExtend 64).setWidth 32 = w := by bv_kernel

set_option maxRecDepth 12288 in
set_option maxHeartbeats 3600000 in
theorem load_effect (cpu : CPU) :
    let out := execute loadCode cpu
    readWords out = readInitialWords cpu.mem (cpu.reg keyReg) (cpu.reg nonceReg)
      (cpu.mem.read32 (cpu.reg counterReg)) ∧
    out.pc = cpu.pc + 78#64 ∧ out.mem = cpu.mem ∧ out.reg 6#5 = 10#64 ∧
    (∀ r, protectedRegister r → r ≠ 6#5 → out.reg r = cpu.reg r) := by
  let out := execute loadCode cpu
  have info := load_bank cpu cpu setup setup_valid rfl (fun _ _ _ _ => rfl)
  change (∀ r, out.reg r = setup.foldl (loadBank cpu) cpu.reg r) ∧ out.mem = _ ∧ out.pc = _ at info
  have pc : BitVec.ofNat 64 (setup.map Load.bytes).sum = 78#64 := by decide +kernel
  refine ⟨?_, info.2.2.trans (by rw [pc]), info.2.1, ?_, ?_⟩
  · apply Vector.ext
    intro i hi
    change (Vector.ofFn fun j => UInt32.ofBitVec ((out.reg (slotReg j)).setWidth 32))[i] = _
    rw [Vector.getElem_ofFn, info.1]
    have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
        i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
    rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (config := { decide := true }) [readInitialWords, setup, loadBank, Load.destination,
        Load.value, List.range_succ, slotReg, read_low] <;> rfl
  · rw [info.1]
    simp (config := { decide := true }) [setup, loadBank, Load.destination, Load.value]
  · intro r protect other
    rw [info.1]
    have disjoint : ∀ op ∈ setup, r ≠ op.destination := by
      intro op belongs
      have any : setup.all (fun x => (x.destination == 6#5) ||
        (List.finRange 16).any (fun i => slotReg i == x.destination)) = true := by decide +kernel
      have found := List.all_eq_true.mp any op belongs
      simp only [Bool.or_eq_true] at found
      rcases found with timer | work
      · rw [eq_of_beq timer]
        exact other
      · obtain ⟨i, _, eq⟩ := List.any_eq_true.mp work
        rw [← eq_of_beq eq]
        exact protect.2 i
    have keep (ops : List Load) (regs : Reg → Addr) (no : ∀ i ∈ ops, r ≠ i.destination) :
        ops.foldl (loadBank cpu) regs r = regs r := by
      induction ops generalizing regs with
      | nil => rfl
      | cons head more step =>
        rw [List.foldl_cons, step _ (fun x hx => no x (by simp [hx])), loadBank,
          if_neg (no head (by simp))]
    exact keep setup cpu.reg disjoint

end Crypto.ChaCha20.RISCV64
