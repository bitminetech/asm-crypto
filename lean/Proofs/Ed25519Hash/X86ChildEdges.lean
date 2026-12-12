import Proofs.Ed25519Hash.X86UpdateAdmission

namespace Crypto.Ed25519.Hash.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (DataByte)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.SHA512Block.X86_64 (seedDecode MachineSeedAccess SeedCallPlacement)
open Crypto.Ed25519.PublicKey.X86_64 (observedDataGrants fragmentPlacement_fromText fragment_keepsText)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (store64_outside)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)

structure CallSiteReady (profile : LinkProfile) (base : Val) (rights : Authority) (original stage : Cpu)
    (site : HashCall) : Prop where
  pc : stage.rip = base + BitVec.ofNat 64 site.argumentOffset
  live : stage.ms = none
  stack : stage.regs.get .rsp = original.regs.get .rsp - 328#64
  text : loaded (image profile).toList base stage
  code : CodeAuthority (image profile).toList base rights
  frame : (openingFrame original).Valid
  stackWrite : ∀ p, (openingFrame original).Contains p → canonical p = true ∧ rights.writable p
  target : canonical (base + shaBaseOffset profile + site.childOffset) = true

private theorem argsNoData (site : HashCall) (s : Cpu) (rights : Authority) :
    observedDataGrants rights site.arguments s := by
  cases site
  · exact ⟨⟨[], rfl, by simp⟩, trivial⟩
  all_goals exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩

theorem CallSiteReady.setup {profile base rights s stage site}
    (ready : CallSiteReady profile base rights s stage site) :
    MachineSeedAccess seedDecode (image profile).toList base rights stage site.arguments :=
  fragmentPlacement_fromText (site.checked profile) ready.pc ready.text ready.code
    (argsNoData site stage rights) (site.argument_effect stage ready.live).2.1

theorem callSlotAddress (s : Cpu) :
    (regionSlice (openingFrame s) 768 8).base = s.regs.get .rsp - 336#64 := by
  change s.regs.get .rsp - 1104#64 + 768#64 = _
  bv_omega

set_option maxRecDepth 10000 in
theorem CallSiteReady.edge {profile base rights s stage site}
    (ready : CallSiteReady profile base rights s stage site) :
    SeedCallPlacement (image profile).toList base rights (run site.arguments stage)
        site.offset (site.displacement profile) := by
  have shape := site.argument_effect stage ready.live
  have placed := ready.setup
  refine site.place ?_ shape.2.1
    (fragment_keepsText placed ready.code ready.text) ready.code ?_ ready.target
  · rw [shape.1, ready.pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    cases site <;> rfl
  · rintro p ⟨j, within, rfl⟩
    change j < 8 at within
    rw [shape.2.2.2.1, ready.stack, BitVec.sub_sub]
    change canonical (s.regs.get .rsp - 336#64 + BitVec.ofNat 64 j) = true ∧
      rights.writable (s.regs.get .rsp - 336#64 + BitVec.ofNat 64 j)
    rw [← callSlotAddress s]
    have valid := regionSlice_valid _ 768 8 ready.frame (by decide : 768 + 8 ≤ 1104)
    exact ready.stackWrite _ (regionSlice_inside _ 768 8 ready.frame (by decide : 768 + 8 ≤ 1104) _
      (caller_region_contains_offset _ valid j within))

theorem CallSiteReady.outside {profile base rights s stage site}
    (ready : CallSiteReady profile base rights s stage site) (p : Val)
    (away : ¬(regionSlice (openingFrame s) 768 8).Contains p) :
    (site.entry profile stage).mem.read p = stage.mem.read p := by
  rw [(site.child_effect stage ready.live ready.edge).1, ready.stack, BitVec.sub_sub]
  have valid := regionSlice_valid _ 768 8 ready.frame (by decide : 768 + 8 ≤ 1104)
  exact store64_outside _ _ _ _ (callSlotAddress s ▸ caller_outside_delta _ valid p away)

theorem CallSiteReady.returnCanonical {profile base rights s stage site}
    (ready : CallSiteReady profile base rights s stage site) :
    canonical (base + BitVec.ofNat 64 (site.offset + 5)) = true := by
  apply (ready.code.code (site.offset + 5) ?_).1
  cases site <;> cases profile <;> decide +kernel

end Crypto.Ed25519.Hash.X86_64
