import Proofs.BlsAggregate.RISCVFrame
import Proofs.SHA512Block.RISCV64WideFrame
import Proofs.BlsFp2Sgn0.RISCVExecute

namespace Crypto.BlsAggregate.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.AES128CTR.RISCV64 (Op)
open Crypto.BlsFp2Sgn0.RISCV64 (execute lift_execute)
open Crypto.SHA512Block.RISCV64 (wideEnter wideEnter_effect)

set_option maxRecDepth 16000
set_option maxHeartbeats 4200000

def scalar (op : Crypto.RISCV64.Op) (len : Nat) : Op :=
  .core (Crypto.Poly1305.RISCV64.scalar op len)

def saveCode := (wideEnter 864).map Op.core

def pointers := [scalar (.add 9 0 10) 2, scalar (.add 18 0 11) 2,
  scalar (.load .double 19 9 8) 4, scalar (.load .double 20 9 16) 4]
def emptyGate := [scalar (.branch .eq 20 0 166) 4]

theorem capture_bytes : capture = saveCode ++ pointers ++ emptyGate := by decide +kernel

def saved (s : CPU) := execute saveCode s

structure SavedFrame (s t : CPU) : Prop where
  stack : t.reg 2#5 = s.reg 2#5 - 976#64
  input : t.reg 10#5 = s.reg 10#5
  output : t.reg 11#5 = s.reg 11#5
  shared : t.reg 12#5 = s.reg 12#5
  link : t.reg 1#5 = s.reg 1#5
  pc : t.pc = s.pc + 56#64
  memory : t.mem = Crypto.HMACSHA256.ARM64.writeWords s.mem (s.reg 2#5 - 112#64)
    (fun i => s.reg (Crypto.HMACSHA256.RISCV64.frameSlot i).register) 13

theorem save_effect (s : CPU) : SavedFrame s (saved s) := by
  have native := wideEnter_effect s 864
  have next : saved s = Crypto.Poly1305.RISCV64.execute (wideEnter 864) s :=
    lift_execute _ _
  have regs : (saved s).regs = (s.put 2#5 (s.reg 2#5 - 976#64)).regs := by rw [next]; exact native.1
  have read (r : BitVec 5) : (saved s).reg r = (s.put 2#5 (s.reg 2#5 - 976#64)).reg r := by
    simp only [CPU.reg, regs]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [read, Crypto.RISCV64.reg_put]; rfl
  · rw [read, Crypto.RISCV64.reg_put]; rfl
  · rw [read, Crypto.RISCV64.reg_put]; rfl
  · rw [read, Crypto.RISCV64.reg_put]; rfl
  · rw [read, Crypto.RISCV64.reg_put]; rfl
  · change s.pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 = _
    simp only [BitVec.add_assoc]
    rfl
  · rw [next]; exact native.2

structure Initialized (s t : CPU) : Prop where
  stack : t.reg 2 = s.reg 2 - 976#64
  input : t.reg 9 = s.reg 10
  output : t.reg 18 = s.reg 11
  offset : t.reg 19 = (saved s).mem.read64 (s.reg 10 + 8#64)
  count : t.reg 20 = (saved s).mem.read64 (s.reg 10 + 16#64)
  pc : t.pc = s.pc + 68#64
  memory : t.mem = (saved s).mem

private theorem capture_aux (s u : CPU) (h : SavedFrame s u) :
    Initialized s (execute pointers u) := by
  have m : u.mem = (saved s).mem := h.memory.trans (save_effect s).memory.symm
  constructor <;> simp (config := {decide := true}) [pointers, execute, scalar, Op.step,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load, h.input,h.pc,m,BitVec.add_assoc, CPU.put, CPU.advance] <;>
    simp [CPU.reg,
      show u.regs[11] = s.regs[11] by simpa [CPU.reg] using h.output,
      show u.regs[2] = s.regs[2] - 976#64 by simpa [CPU.reg] using h.stack]

theorem initial_effect (s : CPU) : Initialized s (execute (saveCode ++ pointers) s) := by
  simpa only [execute,List.foldl_append,saved] using capture_aux s (saved s) (save_effect s)

structure EmptyBranch (s t : CPU) : Prop where
  pc : t.pc = s.pc + if s.reg 20 = 0#64 then 166#64 else 4#64
  regs : t.regs = s.regs
  mem : t.mem = s.mem

theorem empty_branch (s : CPU) : EmptyBranch s (execute emptyGate s) := by
  by_cases h : s.regs[20] = 0#64
  all_goals constructor
  all_goals simp (config := {decide := true}) [emptyGate,execute,Op.step,scalar,
    Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.reg,CPU.advance,CPU.put,h]

#print axioms capture_bytes
#print axioms save_effect
#print axioms initial_effect
#print axioms empty_branch

end Crypto.BlsAggregate.RISCV64
