import Proofs.BlsFp12CyclotomicPow.X86Path

set_option autoImplicit false

namespace Crypto.BlsFp12CyclotomicPow.X86_64

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (DataByte Event)
open Crypto.X86_64.FieldReplay (fetch_loaded)
open Crypto.X86_64.Linked (CodeAuthority LinkedReplay)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.Keccak256 (byteLength)

theorem step_at {start curr : Cpu} {a : Authority} {offset : Nat} {i : Instr} {data : List DataAccess}
    (placed : Placed start curr a) (live : curr.ms = none)
    (pc : curr.rip = start.rip + BitVec.ofNat 64 offset) (fits : offset < 2 ^ 64)
    (bound : offset + i.len ≤ byteLength x86Instructions) (decoded : decodeAt offset = some i)
    (form : WrapperForm i) (seen : observed curr i = some data)
    (grants : ∀ access ∈ data, ∀ p, DataByte access p → canonical p = true ∧
      if access.write then a.writable p else a.readable p) :
    LinkedReplay (wrapperFamily start.rip) a curr [(curr.rip, i, data)] (step i curr) := by
  have fetched := fetch_loaded (placed.image .wrapper) pc fits decoded
  have permitted : PermittedAccesses a curr i data := by
    refine ⟨?_, grants⟩
    intro p hit
    obtain ⟨j, inside, atAddress⟩ := hit
    change j < i.len at inside
    have inImage : offset + j < byteLength x86Instructions := by omega
    have auth := (placed.execute .wrapper).code (offset + j) inImage
    change p = curr.rip + BitVec.ofNat 64 j at atAddress
    rw [atAddress, pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact auth
  exact .step (r := ()) live fetched form seen permitted (.nil _)

theorem LinkedReplay.placed {start curr out : Cpu} {a : Authority} {events : List Event}
    (run : LinkedReplay (wrapperFamily start.rip) a curr events out)
    (before : Placed start curr a) : Placed start out a :=
  ⟨fun image => run.keeps_code (before.execute image) (before.image image), before.execute⟩

theorem imageBorrow {base : Val} (c : Invocation base) : ImageBorrow c.cpu (parameters c.cpu) := by
  constructor
  intro image i inside
  have hit := Crypto.ARM64.Imported.caller_region_contains_offset (text c.cpu image) (c.codeValid image) i inside
  exact .inl (.inl ⟨image, hit⟩)

end Crypto.BlsFp12CyclotomicPow.X86_64
