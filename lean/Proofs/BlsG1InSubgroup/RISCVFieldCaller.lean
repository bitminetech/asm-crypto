import Proofs.BlsG1InSubgroup.RISCVFieldStep

namespace Crypto.BlsG1InSubgroup.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.ARM64.Imported (canRead_cells_eq canWrite_cells_eq)
open EthLib.Cryptography.Bls (Fp)

theorem FieldCallerMemory.transport {base : Addr} {initial s t : CPU}
    (caller : FieldCallerMemory base initial s)
    (stack : t.reg 2#5 = s.reg 2#5) (point : t.reg 9#5 = s.reg 9#5)
    (read : ∀ p, (scopeAt base initial).protected p → s.mem.canRead p 1 = true → t.mem.canRead p 1 = true)
    (write : ∀ p, (fullStack initial).Contains p → s.mem.canWrite p 1 = true → t.mem.canWrite p 1 = true) :
    FieldCallerMemory base initial t where
  stackPosition := stack.trans caller.stackPosition
  originalPointPointer := point.trans caller.originalPointPointer
  stackAligned := caller.stackAligned
  pointAligned := caller.pointAligned
  stackValid := caller.stackValid
  pointValid := caller.pointValid
  betaValid := caller.betaValid
  pointApart := caller.pointApart
  betaApart := caller.betaApart
  stackRead p h := read p (.inr (.inl h)) (caller.stackRead p h)
  stackWrite p h := write p h (caller.stackWrite p h)
  pointRead p h := read p (.inl (.inr (.inr (.inr (.inl h))))) (caller.pointRead p h)
  betaRead p h := read p (.inl (.inr (.inr (.inl h)))) (caller.betaRead p h)

theorem FieldCallerMemory.mark {base : Addr} {initial s t : CPU}
    (caller : FieldCallerMemory base initial s)
    (stack : t.reg 2#5 = s.reg 2#5) (point : t.reg 9#5 = s.reg 9#5)
    (agree : ∀ p, (scopeAt base initial).protected p → s.mem.cells p = t.mem.cells p) :
    FieldCallerMemory base initial t := by
  refine caller.transport stack point (fun p h => ?_) (fun p h => ?_)
  · rw [← canRead_cells_eq s.mem t.mem p 1 (by
      intro j hj
      have zero : j = 0 := by omega
      simpa [zero] using agree p h)]
    exact id
  · rw [← canWrite_cells_eq s.mem t.mem p 1 (by
      intro j hj
      have zero : j = 0 := by omega
      simpa [zero] using agree p (.inr (.inl h)))]
    exact id

theorem FieldStep.caller {base : Addr} {i : Fin 10} {original s t : CPU} {answer : Fp}
    (step : FieldStep base i original s t answer)
    (caller : FieldCallerMemory base original s)
    (read : ∀ p, (scopeAt base original).protected p → s.mem.canRead p 1 = true → t.mem.canRead p 1 = true)
    (write : ∀ p, (fullStack original).Contains p → s.mem.canWrite p 1 = true → t.mem.canWrite p 1 = true) :
    FieldCallerMemory base original t :=
  caller.transport (step.returnState.retained _ (by decide)) (step.returnState.retained _ (by decide)) read write

#print axioms FieldCallerMemory.mark
#print axioms FieldStep.caller

end Crypto.BlsG1InSubgroup.RISCV64
