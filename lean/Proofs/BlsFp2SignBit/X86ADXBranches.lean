import Proofs.BlsFp2SignBit.X86ADXResources

namespace Crypto.BlsFp2SignBit.X86_64.ADX

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.X86_64 (DataByte Event)
open Crypto.X86_64.FieldReplay (loaded decodeAt fetch_loaded)
open Crypto.X86_64.Linked (CodeAuthority LinkedReplay)
open Crypto.Keccak256 (byteLength)

set_option maxRecDepth 14000
set_option maxHeartbeats 8000000

def callEvent (s : Cpu) (i : Instr) : Event := (s.rip, i, [⟨true, s.regs.get .rsp - 8#64, 8⟩])

private theorem call_path {base : Val} {rights : Authority} {s : Cpu} {offset : Nat} {disp : Val}
    (atSite : s.rip = base + BitVec.ofNat 64 offset) (live : s.ms = none)
    (decoded : decodeAt decodeChunk x86ADXInstructions offset = some ⟨.call (.rel disp), 5⟩)
    (valid : offset < 2 ^ 64) (fits : offset + 5 ≤ byteLength x86ADXInstructions)
    (image : loaded x86ADXInstructions base s) (code : CodeAuthority x86ADXInstructions base rights)
    (link : ∀ p, DataByte ⟨true, s.regs.get .rsp - 8#64, 8⟩ p → canonical p = true ∧ rights.writable p) :
    LinkedReplay (family base) rights s [callEvent s ⟨.call (.rel disp), 5⟩]
      (step ⟨.call (.rel disp), 5⟩ s) := by
  let i : Instr := ⟨.call (.rel disp), 5⟩
  have wanted : PermittedAccesses rights s i (callEvent s i).2.2 := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨j, within, rfl⟩
      change j < 5 at within
      rw [atSite, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact code.code _ (by omega)
    · intro a includes p hit
      obtain rfl := List.mem_singleton.mp includes
      exact link _ hit
  refine @LinkedReplay.step Image (family base) rights s (step i s) .wrapper i [] (callEvent s i).2.2
    live ?_ (.branch _) ?_ wanted (.nil _)
  · exact fetch_loaded image atSite valid decoded
  · rfl

theorem first_native_edge {base : Val} {rights : Authority} {s : Cpu}
    (site : s.rip = base + 28#64) (live : s.ms = none)
    (image : loaded x86ADXInstructions base s) (code : CodeAuthority x86ADXInstructions base rights)
    (link : ∀ p, DataByte ⟨true, s.regs.get .rsp - 8#64, 8⟩ p → canonical p = true ∧ rights.writable p) :
    LinkedReplay (family base) rights s [callEvent s firstCall] (step firstCall s) :=
  call_path (offset := 28) site live (by decide +kernel) (by decide) (by decide) image code link

theorem second_native_edge {base : Val} {rights : Authority} {s : Cpu}
    (site : s.rip = base + 45#64) (live : s.ms = none)
    (image : loaded x86ADXInstructions base s) (code : CodeAuthority x86ADXInstructions base rights)
    (link : ∀ p, DataByte ⟨true, s.regs.get .rsp - 8#64, 8⟩ p → canonical p = true ∧ rights.writable p) :
    LinkedReplay (family base) rights s [callEvent s secondCall] (step secondCall s) :=
  call_path (offset := 45) site live (by decide +kernel) (by decide) (by decide) image code link

theorem Invocation.link_writable {base : Val} (c : Invocation base) (s : Cpu)
    (slot : s.regs.get .rsp = stack c.cpu - 56#64) (p : Val)
    (hit : DataByte ⟨true, s.regs.get .rsp - 8#64, 8⟩ p) : canonical p = true ∧ c.authority.writable p := by
  obtain ⟨i, fits, rfl⟩ := hit
  change i < 8 at fits
  have place : stack c.cpu - 64#64 = (wideStack c.cpu).base + BitVec.ofNat 64 280 := by
    simp [wideStack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  change canonical (s.regs.get .rsp - 8#64 + BitVec.ofNat 64 i) = true ∧
    c.authority.writable (s.regs.get .rsp - 8#64 + BitVec.ofNat 64 i)
  rw [slot, BitVec.sub_sub, show 56#64 + 8#64 = 64#64 from rfl, place, BitVec.add_assoc, ← BitVec.ofNat_add]
  have within := caller_region_contains_offset (ownedStack c.cpu)
    (Crypto.HMACSHA256.regionSlice_valid _ _ _ c.stackValid (by change 344 ≤ 352; decide)) (280 + i)
    (by change 280 + i < 344; omega)
  apply c.writeStack
  simpa [ownedStack, Crypto.HMACSHA256.regionSlice] using within

end Crypto.BlsFp2SignBit.X86_64.ADX
