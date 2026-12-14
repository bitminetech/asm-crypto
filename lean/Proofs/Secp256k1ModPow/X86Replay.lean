import Proofs.X25519Mul.X86Public
import Proofs.Secp256k1ModPow.X86LinkedFamily

namespace Crypto.Secp256k1.ModPow.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (DataByte Event)
open Crypto.X86_64.Linked (LinkedReplay CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded fetch_loaded)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.Poly1305.X86_64 (DataGrants localAccesses execute_live_before)
open Crypto.X25519.Mul.X86_64 (publicEvents)
open Crypto.Keccak256 (byteLength)
open Crypto.ChaCha20.X86_64 (execute)

def checkFragment : Nat → List Instr → Bool
  | _, [] => true
  | off, i :: rest =>
    decide (Crypto.X86_64.FieldReplay.decodeAt decodeChunk instructions off = some i ∧
      off + i.len ≤ byteLength instructions ∧ off < 2 ^ 64) &&
      checkForm i && (rest.isEmpty || linear i) && checkFragment (off + i.len) rest

theorem fetch_rights {base : Val} {a : Authority} {s : Cpu} {off : Nat} {i : Instr}
    (rights : CodeAuthority instructions base a) (pc : s.rip = base + BitVec.ofNat 64 off)
    (fits : off + i.len ≤ byteLength instructions) :
    ∀ p, DataByte ⟨false, s.rip, i.len⟩ p → canonical p = true ∧ a.executable p := by
  rintro _ ⟨j, inside, rfl⟩
  change j < i.len at inside
  rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact rights.code _ (by omega)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 5200000 in
theorem fragment_replay {base : Val} {a : Authority} {s : Cpu} {off : Nat} {ops : List Instr}
    (checked : checkFragment off ops = true)
    (pc : s.rip = base + BitVec.ofNat 64 off) (code : loaded instructions base s)
    (rights : CodeAuthority instructions base a) (data : DataGrants a ops s)
    (live : (execute ops s).ms = none) :
    LinkedReplay (familyAt base) a s (publicEvents ops s) (execute ops s) := by
  induction ops generalizing s off with
  | nil => exact .nil _
  | cons i tail ih =>
    simp only [checkFragment, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨⟨⟨decoded, fits, bound⟩, shape⟩, sequential⟩, rest⟩ := checked
    obtain ⟨⟨events, observed, grants⟩, remaining⟩ := data
    have access : PermittedAccesses a s i events := ⟨fetch_rights rights pc fits, grants⟩
    have prior := execute_live_before (i :: tail) s live
    have fetched := fetch_loaded code pc bound decoded
    have attach {out : Cpu} {ev : List Event} (later : LinkedReplay (familyAt base) a (X86.step i s) ev out) :
        LinkedReplay (familyAt base) a s ((s.rip, i, events) :: ev) out :=
      LinkedReplay.step (family := familyAt base) (r := Image.power)
        prior fetched (checked_form shape) observed access later
    cases tail with
    | nil =>
      simpa only [publicEvents, observed, Option.getD_some] using (attach (.nil _))
    | cons j js =>
      have following := execute_live_before (j :: js) (X86.step i s) live
      have counter := next_pc shape prior following (by simpa using sequential)
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at counter
      have loadedAfter := (attach (.nil _)).keeps_code rights code
      have later := ih rest counter loadedAfter remaining live
      simpa only [publicEvents, observed, Option.getD_some] using attach later

theorem entry_checked : checkFragment 0 enter = true := by decide +kernel
theorem copy_checked : checkFragment 126 saveSquare = true := by decide +kernel
theorem gate_checked : checkFragment 166 examineBit = true := by decide +kernel
theorem latch_checked : checkFragment 209 latch = true := by decide +kernel
theorem exit_checked : checkFragment 214 leave = true := by decide +kernel

theorem ProductSite.preparation_checked (site : ProductSite) : checkFragment site.offset (prepare site.squares) = true := by
  cases site <;> decide +kernel

theorem ProductSite.call_checked (site : ProductSite) :
    Crypto.X86_64.FieldReplay.decodeAt decodeChunk instructions (site.offset + site.prepSize) = some site.call := by
  cases site <;> decide +kernel

set_option maxRecDepth 14000 in
theorem ProductSite.call_trace (site : ProductSite) {base : Val} {a : Authority} {s : Cpu}
    (pc : s.rip = base + BitVec.ofNat 64 (site.offset + site.prepSize))
    (code : loaded instructions base s) (rights : CodeAuthority instructions base a)
    (live : s.ms = none)
    (slot : ∀ p, DataByte ⟨true, s.regs.get .rsp - 8#64, 8⟩ p → canonical p = true ∧ a.writable p) :
    LinkedReplay (familyAt base) a s [(s.rip, site.call, [⟨true, s.regs.get .rsp - 8#64, 8⟩])] (step site.call s) := by
  have fits : site.offset + site.prepSize + site.call.len ≤ byteLength instructions := by cases site <;> decide
  let img := familyAt base
  have fetched : Crypto.X86_64.FieldReplay.fetch (img.decoder .power) (img.bytes .power)
      (img.address .power) s = some site.call :=
    fetch_loaded code pc (by cases site <;> decide) site.call_checked
  have grants : PermittedAccesses a s site.call [⟨true, s.regs.get .rsp - 8#64, 8⟩] := by
    refine ⟨fetch_rights rights pc fits, ?_⟩
    intro i occurs p touch
    obtain rfl := List.mem_singleton.mp occurs
    exact slot p touch
  have form : Crypto.X25519.Invert.X86_64.LinkedForm site.call := .directCall site.displacement rfl
  exact LinkedReplay.step (family := img) (r := Image.power) live fetched form rfl grants (.nil _)

end Crypto.Secp256k1.ModPow.X86_64
