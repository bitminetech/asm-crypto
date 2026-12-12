import Proofs.BlsKeyValidatePoint.RISCVPath

set_option maxRecDepth 18000

namespace Crypto.BlsKeyValidate.RISCV64
open Crypto.RISCV64 (CPU Addr Access MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort (Machine OpSchedule)
open Crypto.BlsKeyValidatePoint.RISCV64 (NativeRun Path restrictSchedule)
open Crypto.Baseline (BorrowScope CallAccess)

def shifted {P : Addr → Prop} (env : MemorySchedule P) (offset : Nat) : MemorySchedule P :=
  ⟨fun tick => env.advance (offset + tick), fun tick => env.preserves (offset + tick)⟩

private theorem unshift_op {P Q : Addr → Prop} {env : MemorySchedule P} {incl : ∀ p, Q p → P p}
    {α : Type} {project : _ → Option α} {width : α → Nat} {apply : α → CPU → CPU}
    {observe : α → CPU → List Access} {offset tick : Nat}
    {m n : Machine} {s t : CPU} {events : List (List Access)}
    (run : OpSchedule project width apply observe (restrictSchedule (shifted env offset) incl) tick m s events n t) :
    OpSchedule project width apply observe env (offset + tick) m s events n t := by
  induction run with
  | nil => exact .nil _ _ _
  | cons decoded projection execution _ ih =>
    exact .cons decoded projection execution (by simpa only [Nat.add_assoc] using ih)

theorem rejoin_run {P Q : Addr → Prop} {env : MemorySchedule P} {incl : ∀ p, Q p → P p}
    {offset tick : Nat} {m n : Machine} {s t : CPU} {events : List (List Access)}
    (run : NativeRun (restrictSchedule (shifted env offset) incl) tick m s events n t) :
    NativeRun env (offset + tick) m s events n t := by
  induction run with
  | nil => exact .nil _ _ _
  | segment known here rest ih =>
    exact .segment known (unshift_op here) (by simpa only [Nat.add_assoc] using ih)

theorem rejoin {outer inner : BorrowScope}
    {env : MemorySchedule outer.protected} {incl : ∀ p, inner.protected p → outer.protected p}
    {offset tick : Nat} {m n : Machine} {s t : CPU} {events : List (List Access)}
    (write : ∀ p, inner.exclusive p → outer.exclusive p)
    (child : Path inner (restrictSchedule (shifted env offset) incl) tick m s events n t) :
    Path outer env (offset + tick) m s events n t := by
  refine ⟨rejoin_run child.run, child.state, child.system, ?_⟩
  intro e he a ha
  have h := child.owned e he a ha
  exact ⟨fun p hit => incl p (h.1 p hit), fun p hit => write p (h.2.1 p hit), h.2.2⟩

end Crypto.BlsKeyValidate.RISCV64
