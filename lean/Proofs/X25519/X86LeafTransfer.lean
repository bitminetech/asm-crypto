import Proofs.X25519.X86ScheduledCore

namespace Crypto.X25519.Ladder.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.Keccak256 (byteLength)

private theorem of_poly {base address : Val} {scope : BorrowScope} {a : Authority}
    {s out : Cpu} {bytes : List (Array UInt8)} {ops : List Instr} {events : List Event}
    (run : Crypto.Poly1305.X86_64.Replay bytes address a s ops events out)
    (held : ∀ j < byteLength bytes, scope.protected (address + BitVec.ofNat 64 j))
    (decoder : ∀ {s i}, Crypto.Poly1305.X86_64.fetch bytes address s = some i → Fetched base s i) :
    NativeReplay base scope a s events out := by
  induction run with
  | nil => exact .nil _
  | step live fetched form observed grants _ later =>
    have found : LinkedFetch base scope _ _ := fun m same =>
      decoder ((Crypto.Poly1305.X86_64.fetch_agrees same held).trans fetched)
    exact .cons ⟨live, found, observed_site observed, grants, local_effect form live observed⟩ later

private theorem of_add {base address : Val} {scope : BorrowScope} {a : Authority}
    {s out : Cpu} {bytes : List (Array UInt8)} {ops : List Instr} {events : List Event}
    (run : Crypto.Ed25519.Add.X86_64.Replay bytes address a s ops events out)
    (held : ∀ j < byteLength bytes, scope.protected (address + BitVec.ofNat 64 j))
    (decoder : ∀ {s i}, Crypto.Ed25519.Add.X86_64.fetch bytes address s = some i → Fetched base s i) :
    NativeReplay base scope a s events out := by
  induction run with
  | nil => exact .nil _
  | step live fetched form observed grants _ later =>
    have found : LinkedFetch base scope _ _ := fun m same =>
      decoder ((Crypto.Ed25519.Add.X86_64.fetch_agrees same held).trans fetched)
    exact .cons ⟨live, found, observed_site observed, grants, local_effect form live observed⟩ later

private theorem of_sub {base address : Val} {scope : BorrowScope} {a : Authority}
    {s out : Cpu} {bytes : List (Array UInt8)} {ops : List Instr} {events : List Event}
    (run : Crypto.X25519.Add.X86_64.Replay bytes address a s ops events out)
    (held : ∀ j < byteLength bytes, scope.protected (address + BitVec.ofNat 64 j))
    (decoder : ∀ {s i}, Crypto.X25519.Add.X86_64.fetch bytes address s = some i → Fetched base s i) :
    NativeReplay base scope a s events out := by
  induction run with
  | nil => exact .nil _
  | step live fetched form observed grants _ later =>
    have found : LinkedFetch base scope _ _ := fun m same =>
      decoder ((Crypto.X25519.Add.X86_64.fetch_agrees same held).trans fetched)
    exact .cons ⟨live, found, observed_site observed, grants, local_effect form live observed⟩ later

set_option maxRecDepth 8192 in
theorem of_work {base : Val} {scope : BorrowScope} {a : Authority} {s out : Cpu}
    {job : Work} {events : List Event} (work : WorkReplay base a job s events out)
    (held : ∀ j < byteLength (WorkImage job), scope.protected (workAddress base job + BitVec.ofNat 64 j)) :
    NativeReplay base scope a s events out := by
  cases job with
  | add d l r => exact of_add work held (fun found => .add found)
  | sub d l r => exact of_sub work held (fun found => .sub found)
  | scale d x => exact of_poly work held (fun found => .scale found)
  | mul d l r => exact of_poly work held (fun found => .mul found)

theorem of_swap {base : Val} {scope : BorrowScope} {a : Authority} {s out : Cpu} {events : List Event}
    (work : Crypto.Poly1305.X86_64.Replay Crypto.X25519Cswap.X86_64.instructions (swapAddress base)
      a s Crypto.X25519Cswap.X86_64.code events out)
    (held : ∀ j < byteLength Crypto.X25519Cswap.X86_64.instructions,
      scope.protected (swapAddress base + BitVec.ofNat 64 j)) :
    NativeReplay base scope a s events out :=
  of_poly work held (fun found => .swap found)

end Crypto.X25519.Ladder.X86_64
