import Proofs.BlsFp2Inverse.X86Linked
import Proofs.Poly1305.X86Fragments

namespace Crypto.BlsFp2Inverse.X86_64

open X86 Crypto.Baseline

variable {fast : Bool}
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (CodeAuthority DataGrants checkFragment fragment_replay localAccesses)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.Keccak256 (byteLength)
open Crypto.X86_64.FieldReplay (loaded fetch_loaded)

set_option maxRecDepth 20000

theorem enter_fragment : checkFragment (codeBytes fast .wrapper) 0 enter = true := by cases fast <;> decide +kernel

theorem argument_fragment (site : Site) :
    checkFragment (codeBytes fast .wrapper) (setupOffset site) (arguments site) = true := by
  cases fast <;> cases site <;> decide +kernel

theorem leave_fragment : checkFragment (codeBytes fast .wrapper) 131 leave = true := by cases fast <;> decide +kernel

theorem direct_call (site : Site) :
    Crypto.Poly1305.X86_64.decodeAt (codeBytes fast .wrapper) site.x86Offset = some (callFor fast site) ∧
      site.x86Offset + 5 ≤ byteLength (codeBytes fast .wrapper) ∧ site.x86Offset < 2 ^ 64 := by
  cases fast <;> cases site <;> decide +kernel

theorem lift_wrapper {base : Val} {authority : Authority} {s out : Cpu} {ops : List Instr}
    {events : List Event} (path : Crypto.Poly1305.X86_64.Replay (codeBytes fast .wrapper) base authority s ops events out) :
    LinkedReplay (family fast base) authority s events out := by
  induction path with
  | nil => exact .nil _
  | step live fetch form seen grants rest ih =>
    exact .step (family := family fast base) (r := .wrapper) live fetch (.wrapper (.localInstruction form)) seen grants ih

theorem wrapper_fragment {base : Val} {authority : Authority} {s : Cpu} {off : Nat} {ops : List Instr}
    (checked : checkFragment (codeBytes fast .wrapper) off ops = true)
    (pc : s.rip = base + BitVec.ofNat 64 off) (image : loaded (codeBytes fast .wrapper) base s)
    (code : CodeAuthority (codeBytes fast .wrapper) base authority)
    (grants : DataGrants authority ops s) (live : (execute ops s).ms = none) :
    ∃ events, Crypto.Poly1305.X86_64.Replay (codeBytes fast .wrapper) base authority s ops events (execute ops s) ∧
      LinkedReplay (family fast base) authority s events (execute ops s) := by
  obtain ⟨events, replay⟩ := fragment_replay checked pc image code grants live
  exact ⟨events, replay, lift_wrapper replay⟩

def callAccess (s : Cpu) : Crypto.ARM64.Imported.DataAccess :=
  ⟨true, s.regs.get .rsp - 8#64, 8⟩

theorem enter_site {base : Val} {authority : Authority} {s : Cpu} (site : Site)
    (image : loaded (codeBytes fast .wrapper) base s) (code : CodeAuthority (codeBytes fast .wrapper) base authority)
    (pc : s.rip = base + BitVec.ofNat 64 site.x86Offset) (live : s.ms = none)
    (valid : canonical (target fast site base) = true)
    (stack : ∀ p, DataByte (callAccess s) p → canonical p = true ∧ authority.writable p) :
    LinkedReplay (family fast base) authority s [(s.rip, callFor fast site, [callAccess s])] (entered fast site base s) := by
  have granted : PermittedAccesses authority s (callFor fast site) [callAccess s] := by
    constructor
    · rintro p ⟨i, fits, rfl⟩
      change i < 5 at fits
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact code.code _ (by have bound := (direct_call (fast := fast) site).2.1; omega)
    · intro access member p inside
      obtain rfl := List.mem_singleton.mp member
      exact stack p inside
  have fetched := fetch_loaded image pc (direct_call (fast := fast) site).2.2 (direct_call (fast := fast) site).1
  rw [← call_effect fast site base s live pc valid]
  exact .step (family := family fast base) (r := .wrapper) live fetched
    (.wrapper (.directCall _ rfl)) (by cases fast <;> cases site <;> rfl) granted (.nil _)

end Crypto.BlsFp2Inverse.X86_64
