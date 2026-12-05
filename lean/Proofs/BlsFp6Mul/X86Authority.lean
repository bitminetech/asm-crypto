import Proofs.BlsFp2Mul.X86Complete
import Proofs.BlsFp2Add.X86Equal
import Proofs.BlsFp2Sub.X86Equal
import Proofs.BlsFp2MulNr.X86Equal

namespace Crypto.BlsFp6Mul.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event DataByte)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses ScopedAuthority)

def restrict (outer : Authority) (scope : BorrowScope) : Authority :=
  ⟨fun p => outer.readable p ∧ scope.protected p,
   fun p => outer.writable p ∧ scope.exclusive p,
   fun p => outer.executable p ∧ scope.protected p⟩

theorem restricted (outer : Authority) (scope : BorrowScope) : ScopedAuthority scope (restrict outer scope) :=
  ⟨fun _ h => h.2, fun _ h => h.2, fun _ h => h.2⟩

structure Subset (inner outer : Authority) : Prop where
  read : ∀ p, inner.readable p → outer.readable p
  write : ∀ p, inner.writable p → outer.writable p
  exec : ∀ p, inner.executable p → outer.executable p

theorem restriction_subset (outer : Authority) (scope : BorrowScope) :
    Subset (restrict outer scope) outer :=
  ⟨fun _ h => h.1, fun _ h => h.1, fun _ h => h.1⟩

theorem permits_weaken {a b : Authority} (held : Subset a b)
    {s : Cpu} {i : Instr} {data} (ready : PermittedAccesses a s i data) :
    PermittedAccesses b s i data := by
  refine ⟨fun p hp => ⟨(ready.1 p hp).1, held.exec p (ready.1 p hp).2⟩, ?_⟩
  intro access present p byte
  have grant := ready.2 access present p byte
  refine ⟨grant.1, ?_⟩
  cases mode : access.write
  · exact held.read p (by simpa [mode] using grant.2)
  · exact held.write p (by simpa [mode] using grant.2)

open Crypto.X86_64.FieldReplay (Replay)

theorem field_weaken {a b : Authority} (held : Subset a b) {decoder} {bytes} {base}
    {curr out : Cpu} {ops : List Instr} {events : List Event}
    (path : Replay decoder bytes base a curr ops events out) :
    Replay decoder bytes base b curr ops events out := by
  induction path with
  | nil s => exact .nil s
  | step live site op seen grants _ ih =>
    exact .step live site op seen (permits_weaken held grants) ih

theorem modular_weaken {a b : Authority} (held : Subset a b) {bytes} {base}
    {curr out : Cpu} {ops : List Instr} {events : List Event}
    (path : Crypto.P256.ModAdd.X86_64.Replay bytes base a curr ops events out) :
    Crypto.P256.ModAdd.X86_64.Replay bytes base b curr ops events out := by
  induction path with
  | nil s => exact .nil s
  | step live site op seen grants _ ih =>
    exact .step live site op seen (permits_weaken held grants) ih

theorem scalar_weaken {a b : Authority} (held : Subset a b) {base}
    {curr out : Cpu} {ops : List Instr} {events : List Event}
    (path : Crypto.BlsFpMul.X86_64.Replay base a curr ops events out) :
    Crypto.BlsFpMul.X86_64.Replay base b curr ops events out := by
  induction path with
  | nil s => exact .nil s
  | step live site op seen grants _ ih =>
    exact .step live site op seen (permits_weaken held grants) ih

theorem multiply_weaken {a b : Authority} (held : Subset a b) {start curr out : Cpu} {events}
    (path : Crypto.BlsFp2Mul.X86_64.Path start a curr events out) :
    Crypto.BlsFp2Mul.X86_64.Path start b curr events out := by
  induction path with
  | nil s => exact .nil s
  | segment image step _ ih => exact .segment image (field_weaken held step) ih
  | modular step _ ih => exact .modular (modular_weaken held step) ih
  | montgomery step _ ih => exact .montgomery (scalar_weaken held step) ih
  | call site live fetched atPC address permissions _ ih =>
    exact .call site live fetched atPC address (permits_weaken held permissions) ih

end Crypto.BlsFp6Mul.X86_64
