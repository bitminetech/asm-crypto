import Proofs.BlsFp12CyclotomicPow.X86Step

set_option autoImplicit false

namespace Crypto.BlsFp12CyclotomicPow.X86_64

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Keccak256 (byteLength)
open Crypto.ChaCha20.X86_64 (execute)

/-- Inputs to replaying a native fragment. The current address is checked even
for control transfers. Grants and observation lists come from the current CPU. -/
inductive Ready (start : Cpu) (a : Authority) : Cpu → List Instr → Prop where
  | nil (s : Cpu) : Ready start a s []
  | cons {s : Cpu} {i : Instr} {tail : List Instr} {data : List DataAccess} (offset : Nat)
      (live : s.ms = none) (pc : s.rip = start.rip + BitVec.ofNat 64 offset)
      (fits : offset < 2 ^ 64) (image : offset + i.len ≤ byteLength x86Instructions)
      (bound : decodeAt offset = some i) (shape : WrapperForm i)
      (seen : observed s i = some data)
      (grants : ∀ access ∈ data, ∀ p, DataByte access p → canonical p = true ∧
        if access.write then a.writable p else a.readable p)
      (after : Ready start a (step i s) tail) : Ready start a s (i :: tail)

def observations : List Instr → Cpu → List Event
  | [], _ => []
  | i :: rest, s =>
      (s.rip, i, (observed s i).getD []) :: observations rest (step i s)

theorem observations_append (a b : List Instr) (s : Cpu) :
    observations (a ++ b) s = observations a s ++ observations b (execute a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons i rest ih => simp only [List.cons_append, observations, execute, List.foldl_cons, ih]

@[simp] theorem observations_length (ops : List Instr) (s : Cpu) : (observations ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons i rest ih => simp [observations, ih]

theorem replay_exact {start curr : Cpu} {a : Authority} {ops : List Instr}
    (ready : Ready start a curr ops) (placed : Placed start curr a) :
    LinkedReplay (wrapperFamily start.rip) a curr (observations ops curr) (execute ops curr) := by
  induction ready with
  | nil => exact .nil _
  | cons off live pc fits bound decoded form seen grants _ ih =>
    have one := step_at placed live pc fits bound decoded form seen grants
    have later := ih (LinkedReplay.placed one placed)
    simp only [observations, seen, Option.getD_some]
    exact one.append later

theorem replay {start curr : Cpu} {a : Authority} {ops : List Instr}
    (ready : Ready start a curr ops) (placed : Placed start curr a) :
    ∃ events, LinkedReplay (wrapperFamily start.rip) a curr events (execute ops curr) ∧
      events.length = ops.length := by
  induction ready with
  | nil => exact ⟨[], .nil _, rfl⟩
  | cons off live pc fits bound decoded form seen grants _ ih =>
    have one := step_at placed live pc fits bound decoded form seen grants
    obtain ⟨events, suffix, length⟩ := ih (LinkedReplay.placed one placed)
    exact ⟨_ :: events, one.append suffix, by simp [length]⟩

end Crypto.BlsFp12CyclotomicPow.X86_64
