import Proofs.KzgBitReversal.RISCV64Trace

namespace Crypto.KzgBitReversal.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (Op execute Replay loaded CodeGrants DataGrants checkFragment fragment_replay)
open Crypto.X25519.Add.RISCV64 (scalar)

def entered (s : CPU) : CPU := execute prepareInputs s

theorem entered_state (s : CPU) :
    (entered s).mem = s.mem ∧ (entered s).pc = s.pc + 4 ∧
    (∀ r, r ≠ 11#5 → r ≠ 12#5 → (entered s).reg r = s.reg r) ∧
    (entered s).reg 11#5 = s.mem.read64 (s.reg 11#5) ∧
    (entered s).reg 12#5 = s.mem.read64 (s.reg 12#5) := by
  simp [entered, prepareInputs, execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Width.load,  Crypto.RISCV64.reg_put,  Crypto.RISCV64.reg_advance, BitVec.add_assoc]
  intro r first second
  by_cases zero : r = 0#5 <;> simp [zero, first, second, CPU.reg]

def inputTrace (pc order stride : Addr) : List (List Access) :=
  [[.fetch pc 2, .read order .double], [.fetch (pc + 2) 2, .read stride .double]]

theorem enter_trace (s : CPU) :
    Crypto.Poly1305.RISCV64.observations prepareInputs s = inputTrace s.pc (s.reg 11#5) (s.reg 12#5) := by
  simp [prepareInputs, inputTrace, Crypto.Poly1305.RISCV64.observations, scalar,
    Op.step, Op.accesses, Crypto.HMACSHA256.RISCV64.Op.width, Crypto.ChaCha20.RISCV64.Op.width, Crypto.ChaCha20.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Op.accesses,  Crypto.RISCV64.reg_put, CPU.advance,
    Crypto.RISCV64.Width.load, CPU.reg, CPU.put, Vector.getElem_set]

theorem enter_replay {base : Addr} (s : CPU) (pc : s.pc = base)
    (image : loaded riscvInstructions base s) (exec : CodeGrants riscvInstructions base s)
    (orderAlign : (s.reg 11#5).toNat % 8 = 0) (strideAlign : (s.reg 12#5).toNat % 8 = 0)
    (order : s.mem.canRead (s.reg 11#5) 8 = true) (stride : s.mem.canRead (s.reg 12#5) 8 = true) :
    ∃ events, Replay riscvInstructions base s prepareInputs events (entered s) := by
  have checked : checkFragment riscvInstructions 0 prepareInputs = true := by decide +kernel
  have atStart : s.pc = base + 0#64 := by simpa using pc
  apply fragment_replay checked atStart image exec
  simp [prepareInputs, DataGrants, scalar, Op.step, Op.accesses, Crypto.HMACSHA256.RISCV64.Op.width, Crypto.ChaCha20.RISCV64.Op.width, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Op.accesses,
    Crypto.RISCV64.Width.load,  Crypto.RISCV64.reg_put,  Crypto.RISCV64.reg_advance,
    Access.permitted, Crypto.RISCV64.Width.bytes, orderAlign, strideAlign, order, stride]

end Crypto.KzgBitReversal.RISCV64
