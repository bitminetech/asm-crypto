import Proofs.Ed25519PublicKey.RISCV64CallerRound
import Proofs.Ed25519PublicKey.RISCV64PointMulReference

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)

private theorem counterValue (n : Fin 256) :
    255#64 - BitVec.ofNat 64 n.val = BitVec.ofNat 64 (255 - n.val) := by
  revert n
  decide +kernel

structure CallerPointLoopState (base sp scalar : Addr) (n : Nat) (s : CPU) : Prop where
  memory : PointRoundMemory base sp scalar s
  pc : s.pc = base + (if n < 256 then 172#64 else 258#64)
  stack : s.reg 2#5 = sp
  scalarPtr : s.reg 9#5 = scalar
  counter : s.reg 18#5 = 255#64 - BitVec.ofNat 64 n

private theorem CallerPointLoopState.ready {base sp scalar : Addr} {n : Nat} {s : CPU}
    (state : CallerPointLoopState base sp scalar n s) (bound : n < 256) :
    PointRoundReady base sp scalar ⟨255 - n, by omega⟩ s :=
  ⟨state.memory, state.pc.trans (by rw [if_pos bound]), state.stack, state.scalarPtr,
    state.counter.trans (counterValue ⟨n, bound⟩)⟩

private theorem bouncePC (base : Addr) (n : Nat) :
    (base + 252#64) + (if 0 < 255 - n then -80#64 else 6#64) =
    base + (if n + 1 < 256 then 172#64 else 258#64) := by
  rw [BitVec.add_assoc]
  by_cases h : n + 1 < 256
  · rw [if_pos h, if_pos (by omega : 0 < 255 - n)]
    rfl
  · rw [if_neg h, if_neg (by omega : ¬ 0 < 255 - n)]
    rfl

set_option maxRecDepth 8192 in
private theorem CallerPointLoopState.advance {base sp scalar : Addr} {n : Nat} {s : CPU}
    (state : CallerPointLoopState base sp scalar n s) (bound : n < 256)
    {scope : Crypto.Baseline.BorrowScope} (rights : ScopedPermissions scope s.mem)
    (round : CallerPointRound base sp scalar s) :
    CallerPointLoopState base sp scalar (n + 1) (mulIteration s) := by
  have ran := mulIteration_borrowed _ round.placement rights
  have g := round.geometry
  let u := mulSelected s
  have index : u.reg 18#5 = BitVec.ofNat 64 (255 - n) :=
    (mulSelected_index_of_calls s g.beforeDouble g.doubleFrame g.beforeAdd g.addFrame).trans
      (state.ready bound).counter
  have branch := scalarLoopLatch_effect u ⟨255 - n, by omega⟩ index
  have pc : (mulIteration s).pc = _ :=
    branch.1.trans ((congrArg (· + (if 0 < 255 - n then -80#64 else 6#64)) round.latchPC).trans (bouncePC base n))
  have stack := (mulIteration_reference s g).stack.trans state.stack
  have ptr := (mulIteration_keeps s g 9#5 (.inr rfl)).trans state.scalarPtr
  have next := mulIteration_index s g
  rw [state.counter, BitVec.sub_sub, ← BitVec.ofNat_add] at next
  exact ⟨state.memory.follow ran, pc, stack, ptr, next⟩

structure CallerPointLoop (base sp scalar : Addr) (s : CPU) (scope : Crypto.Baseline.BorrowScope)
    (n : Nat) where
  state : CallerPointLoopState base sp scalar n (mulLoop s n)
  borrowed : BorrowedPhase scope.protected s (mulLoop s n)
  rounds : ∀ i < n, CallerPointRound base sp scalar (mulLoop s i)

set_option maxRecDepth 8192 in
noncomputable def callerPointLoop {base sp scalar : Addr} {s : CPU}
    (initial : CallerPointLoopState base sp scalar 0 s)
    {scope : Crypto.Baseline.BorrowScope} (rights : ScopedPermissions scope s.mem)
    (n : Nat) (bound : n ≤ 256) : CallerPointLoop base sp scalar s scope n := by
  induction n with
  | zero => exact ⟨initial, ⟨[], .nil _⟩, fun i hi => False.elim (Nat.not_lt_zero i hi)⟩
  | succ n ih =>
    let front := ih (by omega)
    have h : n < 256 := by omega
    have grant := rights.preserved front.borrowed.permissions
    let round := pointRound_admitted (front.state.ready h) grant
    have tail := mulIteration_borrowed _ round.placement grant
    refine ⟨front.state.advance h grant round, front.borrowed.trans tail, ?_⟩
    intro i fit
    by_cases prior : i < n
    · exact front.rounds i prior
    · have eq : i = n := by omega
      exact eq.symm ▸ round

theorem callerPointLoop_sail {base sp scalar : Addr} {s : CPU}
    (initial : CallerPointLoopState base sp scalar 0 s)
    {scope : Crypto.Baseline.BorrowScope} (rights : ScopedPermissions scope s.mem) :
    NativePhase s (mulLoop s 256) :=
  mulLoop_sail _ _ (fun i fit => ((callerPointLoop initial rights 256 (by decide)).rounds i fit).placement)

end Crypto.Ed25519.PublicKey.RISCV64
