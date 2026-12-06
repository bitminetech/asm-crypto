import Proofs.Ed25519PublicKey.RISCV64CallerPowerRound
import Proofs.Ed25519PublicKey.RISCV64PowerLoopPublicTrace

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)

structure CallerPowerStart (base sp exponent : Addr) (s : CPU) : Prop where
  memory : PowerRoundMemory base sp exponent s
  pc : s.pc = base + 70#64
  stack : s.reg 2#5 = sp
  table : s.reg 18#5 = exponent
  counter : s.reg 9#5 = 254#64

structure CallerPowerLoop (s : CPU) (scope : Crypto.Baseline.BorrowScope) (n : Nat) where
  borrowed : BorrowedPhase scope.protected s (powerLoop s n)
  rounds : ∀ i < n, PowerIterationPlacement (powerLoop s i)

set_option maxRecDepth 8192 in
theorem callerPower_ready {base sp exponent : Addr} {s : CPU} {P}
    (initial : CallerPowerStart base sp exponent s)
    (n : Nat) (bound : n < 255) (ran : BorrowedPhase P s (powerLoop s n)) :
    CallerPowerReady base sp exponent ⟨254 - n, by omega⟩ (powerLoop s n) := by
  have even : s.pc.toNat % 2 = 0 := by rw [initial.pc]; exact forwardEven base 70 initial.memory.even (by decide)
  have control := powerLoop_control s even initial.counter n bound
  have rounds (i : Nat) (fit : i < n) : PowerRoundGeometry (powerLoop s i) :=
    powerLoop_roundGeometry s even initial.counter i (by omega)
  have spKept := powerLoop_stack s n rounds
  have expKept := powerLoop_keeps s n 18#5 (.inr rfl) rounds
  exact ⟨initial.memory.follow ran, control.1.trans initial.pc, spKept.trans initial.stack,
    expKept.trans initial.table, control.2⟩

set_option maxRecDepth 8192 in
noncomputable def callerPower_loop {base sp exponent : Addr} {s : CPU}
    (initial : CallerPowerStart base sp exponent s)
    {scope : Crypto.Baseline.BorrowScope} (rights : ScopedPermissions scope s.mem)
    (n : Nat) (bound : n ≤ 255) : CallerPowerLoop s scope n := by
  induction n with
  | zero => exact ⟨⟨[], .nil _⟩, fun i hi => False.elim (Nat.not_lt_zero i hi)⟩
  | succ n ih =>
    let front := ih (by omega)
    have fit : n < 255 := by omega
    have ready := callerPower_ready initial n fit front.borrowed
    have access := rights.preserved front.borrowed.permissions
    let round := callerPowerRound ready access
    have step := powerIteration_borrowed _ round access
    refine ⟨front.borrowed.trans step, ?_⟩
    intro i lo
    by_cases early : i < n
    · exact front.rounds i early
    · have same : i = n := by omega
      exact same.symm ▸ round

theorem callerPower_loopSail {base sp exponent : Addr} {s : CPU}
    (initial : CallerPowerStart base sp exponent s)
    {scope : Crypto.Baseline.BorrowScope} (rights : ScopedPermissions scope s.mem) :
    NativePhase s (powerLoop s 255) :=
  powerLoop_sail _ _ (callerPower_loop initial rights 255 (by decide)).rounds

end Crypto.Ed25519.PublicKey.RISCV64
