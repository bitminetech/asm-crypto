import Proofs.KzgCellChallenge.X86Count
import Proofs.KzgCellChallenge.X86Invocation
import Proofs.KzgChallenge.X86Setup

namespace Crypto.Kzg.CellChallenge.X86_64

open X86
open Crypto.Kzg.Challenge.X86_64 (move_q lea_q store_imm_q)
open Crypto.HMACSHA256.X86_64 (saveCode enteredFrame enter_frame)

def loadQ (dst base : GPR) (off : Val) (len : Nat) : Instr :=
  ⟨.mov .q (.reg dst) (.mem {base := some base, disp := off}), len⟩

def storeQ (base src : GPR) (off : Val) (len : Nat) : Instr :=
  ⟨.mov .q (.mem {base := some base, disp := off}) (.reg src), len⟩

def arguments : List Instr := [
  ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩, ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩,
  ⟨.mov .q (.reg .r12) (.reg .rdx), 3⟩, loadQ .r13 .rbp 0 4, loadQ .r14 .rbp 16 4]

def countStores : List Instr := [
  storeQ .r12 .rax 16 5, ⟨.bin .add .q (.reg .rax) (.imm 24#64), 4⟩,
  storeQ .r12 .rax 0 4, ⟨.mov .q (.mem {base := some .r12, disp := 8#64}) (.imm 24#64), 9⟩]

def domainCode : List Instr := [
  ⟨.mov .q (.reg .rax) (.mem {ripRel := true, disp := 0x210c#64}), 7⟩,
  storeQ .r12 .rax 24 5,
  ⟨.mov .q (.reg .rax) (.mem {ripRel := true, disp := 0x2108#64}), 7⟩,
  storeQ .r12 .rax 32 5,
  ⟨.mov .q (.reg .rax) (.imm 0x0010000000000000#64), 10⟩, storeQ .r12 .rax 40 5,
  ⟨.mov .q (.reg .rax) (.imm 0x4000000000000000#64), 10⟩, storeQ .r12 .rax 48 5,
  ⟨.mov .q (.reg .rax) (.reg .r13), 3⟩, ⟨.bswap .q .rax, 3⟩, storeQ .r12 .rax 56 5,
  ⟨.mov .q (.reg .rax) (.reg .r14), 3⟩, ⟨.bswap .q .rax, 3⟩, storeQ .r12 .rax 64 5]

def seedCode : List Instr := [
  ⟨.lea .q .rdi {base := some .r12, disp := 72#64}, 5⟩,
  ⟨.bin .xor .d (.reg .r15) (.reg .r15), 3⟩]

theorem exact_prologue (image : Image) :
    Crypto.HMACSHA256.X86_64.decodeRange (routine image) 0 7 = some (saveCode .key) := by
  cases image <;> decide +kernel

theorem exact_prefix (image : Image) :
    [14, 17, 20, 23, 27].mapM (decodeAt image) = some arguments ∧
    [47, 52, 56, 60].mapM (decodeAt image) = some countStores ∧
    [69, 76, 81, 88, 93, 103, 108, 118, 123, 126, 129, 134, 137, 140].mapM
      (decodeAt image) = some domainCode ∧
    [145, 150].mapM (decodeAt image) = some seedCode := by
  cases image <;> decide +kernel

theorem frame_entry (image : Image) (s : Cpu) (alive : s.ms = none) :
    run (saveCode .key) s = enteredFrame .key s := by
  have exact := enter_frame .key s alive
  rw [Crypto.HMACSHA256.X86_64.runRange, Crypto.HMACSHA256.X86_64.prologue_decoded, Option.map_some] at exact
  exact Option.some.inj exact

theorem load_effect (s : Cpu) (reg src : GPR) (off : Val) (len : Nat) (alive : s.ms = none) :
    step (loadQ reg src off len) s =
      {s with
        regs := s.regs.set reg (s.mem.readSize .q (s.regs.get src + off))
        rip := s.rip + BitVec.ofNat 64 len} := by
  rw [loadQ, step_mov_reg_mem .q reg _ alive rfl]
  simp [Cpu.readMem, Ea.addr, Ea.offset, Value.writeView_q]

theorem store_effect (s : Cpu) (dst src : GPR) (off : Val) (len : Nat) (alive : s.ms = none) :
    step (storeQ dst src off len) s =
      {s with
        mem := s.mem.writeSize .q (s.regs.get dst + off) (s.regs.get src)
        rip := s.rip + BitVec.ofNat 64 len} := by
  simp [storeQ, step, Cpu.stopped, alive, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.getReg, Cpu.writeMem, Cpu.setRip, Ea.addr, Ea.offset, Value.trunc_q]

def argumentState (s : Cpu) : Cpu :=
  let m := s.mem.readSize .q (s.regs.get .rsi)
  let n := s.mem.readSize .q (s.regs.get .rsi + 16#64)
  {s with
    regs := ((((s.regs.set .rbx (s.regs.get .rdi)).set .rbp (s.regs.get .rsi)).set
      .r12 (s.regs.get .rdx)).set .r13 m).set .r14 n
    rip := s.rip + 17#64}

theorem arguments_effect (s : Cpu) (alive : s.ms = none) :
    run arguments s = argumentState s := by
  simp only [arguments, run, List.foldl_cons, List.foldl_nil]
  simp (disch := exact alive) only [move_q, load_effect]
  simp (config := {decide := true}) [argumentState, Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc]

def countMemory (s : Cpu) : Mem :=
  let work := s.regs.get .r12
  let count := s.regs.get .rax
  (((s.mem.writeSize .q (work + 16#64) count).writeSize .q work (count + 24#64)).writeSize
    .q (work + 8#64) 24#64)

theorem count_stores (s : Cpu) (alive : s.ms = none) :
    let out := run countStores s
    out.mem = countMemory s ∧ out.rip = s.rip + 22#64 ∧ out.ms = none ∧
      ∀ r, r ≠ .rax → out.regs.get r = s.regs.get r := by
  simp only [countStores, run, List.foldl_cons, List.foldl_nil]
  rw [store_effect _ _ _ _ _ alive]
  simp (config := {decide := true}) [storeQ, step, Cpu.stopped, alive, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.writeMem, Cpu.setFlags, Value.trunc_q,
    Value.writeView_q, Ea.addr, Ea.offset, countMemory, Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc]
  constructor
  · simp [Flags.addResult, Value.trunc_q]
  · intro r away
    exact Regs.get_set_ne _ _ _ _ (Ne.symm away)

end Crypto.Kzg.CellChallenge.X86_64
