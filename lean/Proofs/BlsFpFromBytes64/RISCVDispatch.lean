import Proofs.BlsFpFromBytes64.RISCVArguments
import Proofs.BlsFpFromBytes64.RISCVLinked

namespace Crypto.BlsFpFromBytes64.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations runDecoded run_core)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)

def callCode (i : Stage) : List Op := (i.arguments ++ [i.call]).map .core

theorem call_checked (i : Stage) : checkFragment Image.wrapper.bytes i.setupOffset (callCode i) = true := by
  cases i <;> decide +kernel

private theorem call_grants (i : Stage) (s : CPU) : DataGrants (callCode i) s := by
  cases i <;> simp [callCode, Stage.arguments, Stage.call, lowArguments, highArguments, addArguments,
    callAt, DataGrants, Op.accesses, Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses, Crypto.X25519.Add.RISCV64.scalar]

theorem call_path {start curr : CPU} (placed : Placed start curr) (i : Stage)
    (pc : curr.pc = start.pc + BitVec.ofNat 64 i.setupOffset) :
    Path start curr (observations (callCode i) curr) (entered i curr) := by
  have routed := Path.one placed .wrapper (call_checked i) (by exact pc) (call_grants i curr)
  rw [callCode, run_core, Crypto.Poly1305.RISCV64.execute_append] at routed
  exact routed

structure Entered (i : Stage) (base : Addr) (s t : CPU) : Prop where
  code : t.pc = i.callee.address base
  link : t.reg 1 = base + BitVec.ofNat 64 (i.callOffset + 4)
  output : t.reg 10 = (i.values base s).1
  left : t.reg 11 = (i.values base s).2.1
  right : t.reg 12 = (i.values base s).2.2
  stack : t.reg 2 = s.reg 2
  saved : t.reg 9 = s.reg 9
  memory : t.mem = s.mem

theorem entered_effect (i : Stage) (base : Addr) (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 i.setupOffset) :
    Entered i base s (entered i s) := by
  have prep := arguments_effect i base s pc
  have target := entered_link i base s pc
  have preserved (r : Reg) (other : r ≠ 1) : (entered i s).reg r = (stateArgs i s).reg r := by
    change ((stateArgs i s).put 1 ((stateArgs i s).pc + 4#64)).reg r = _
    rw [Crypto.RISCV64.reg_put, if_neg other]
    by_cases zero : r = 0
    · rw [zero, if_pos rfl, Crypto.RISCV64.reg_zero]
    · rw [if_neg zero]
  exact ⟨target.1, target.2, (preserved 10 (by decide)).trans prep.output,
    (preserved 11 (by decide)).trans prep.left, (preserved 12 (by decide)).trans prep.right,
    (preserved 2 (by decide)).trans prep.stack, (preserved 9 (by decide)).trans prep.saved, prep.memory⟩

end Crypto.BlsFpFromBytes64.RISCV64
