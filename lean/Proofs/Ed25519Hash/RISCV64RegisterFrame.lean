import Proofs.Ed25519Hash.RISCV64Completed
import Proofs.Ed25519Hash.RISCV64ChildRegisterFrame

namespace Crypto.Ed25519.Hash.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.Poly1305.RISCV64 (execute callerEnter)

local macro "platformStep " p:term : tactic =>
  `(tactic| refine (static_register _ _ _ $p (by decide +kernel) (by decide +kernel)).trans ?_)

private theorem copyWrapper (s : CPU) (n : Nat) (r : Reg) (h : PlatformRegister r) :
    (copyPrefix s n).reg r = s.reg r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [copyPrefix]
    platformStep h
    exact ih

set_option maxRecDepth 8192 in
theorem wrapperInit_platform (s : CPU) (words : Nat) (r : Reg) (h : PlatformRegister r) :
    (initialized s words).reg r = s.reg r := by
  unfold initialized Crypto.SHA512.RISCV64.rvRun initEntry copied opened entered
  platformStep h
  platformStep h
  refine (copyWrapper _ _ _ h).trans ?_
  platformStep h
  platformStep h
  rfl

theorem handoff_platform (child : HashChild) (s : CPU) (r : Reg) (h : PlatformRegister r) :
    (execute child.phase.program s).reg r = s.reg r := by
  cases child <;> exact static_register _ _ _ h (by decide +kernel) (by decide +kernel)

theorem returned_platform (s : CPU) (r : Reg) (h : PlatformRegister r) :
    (RISCV64.returned s).reg r = s.reg r :=
  static_register _ _ _ h (by decide +kernel) (by decide +kernel)

end Crypto.Ed25519.Hash.RISCV64
