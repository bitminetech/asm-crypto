import Proofs.Ed25519Hash.X86InitChild
import Proofs.SHA512Update.X86MatchedResult

namespace Crypto.Ed25519.Hash.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice stackRegion)
open Crypto.SHA512Update.X86_64 (frameRegion contextRegion linkRegion descriptorRegion codeRegion)
open Crypto.X86_64 (byteView)
open Crypto.SHA512Update.ARM64 (readInput StateMatches)

abbrev updateBase (profile : LinkProfile) (base : Val) := shaBase profile base + 176#64

structure UpdateSite (s stage : Cpu) (site : HashCall) (desc : Val) : Prop where
  isUpdate : site = .prefix ∨ site = .message
  stack : stage.regs.get .rsp = s.regs.get .rsp - 328#64
  live : stage.ms = none
  descriptor : site.argumentTwo stage = desc

structure UpdateGeometry (profile : LinkProfile) (base : Val) (s child : Cpu)
    (desc : Val) (extent : Nat) : Prop where
  frame : frameRegion child = regionSlice (openingFrame s) 0 768
  context : contextRegion child = regionSlice (openingFrame s) 776 200
  link : linkRegion child = regionSlice (openingFrame s) 768 8
  descriptor : descriptorRegion child extent = ⟨desc, extent⟩
  code : codeRegion (updateBase profile base) = regionSlice (shaRegion profile base) 176 2384

theorem UpdateSite.geometry {profile base rights s stage site desc extent}
    (h : UpdateSite s stage site desc)
    (edge : Crypto.SHA512Block.X86_64.SeedCallPlacement (image profile).toList base rights
      (run site.arguments stage) site.offset (site.displacement profile))
    (called : Called profile base site stage (site.entry profile stage)) :
    UpdateGeometry profile base s (site.entry profile stage) desc extent := by
  have effects := site.child_effect stage h.live edge
  have stack := called.stack
  have arg := effects.2.1
  have src := effects.2.2.1
  refine ⟨?_, ?_, ?_, ?_, rfl⟩
  · unfold frameRegion regionSlice openingFrame stackRegion
    rw [stack, h.stack, BitVec.add_zero]
    rw [BitVec.sub_sub, BitVec.sub_sub]
    rfl
  · unfold contextRegion regionSlice openingFrame stackRegion
    rw [arg, h.stack]
    exact congrArg (fun p => (⟨p, _⟩ : Region)) (show _ = _ by bv_omega)
  · unfold linkRegion regionSlice openingFrame stackRegion
    rw [stack, h.stack]
    exact congrArg (fun p => (⟨p, _⟩ : Region)) (show _ = _ by bv_omega)
  · unfold descriptorRegion
    rw [src, h.descriptor]

theorem UpdateSite.writeLink {profile base s stage site desc}
    (h : UpdateSite s stage site desc)
    (edge : Crypto.SHA512Block.X86_64.SeedCallPlacement (image profile).toList base rights
      (run site.arguments stage) site.offset (site.displacement profile)) :
    (site.entry profile stage).mem =
      stage.mem.writeSize .q (s.regs.get .rsp - 336#64) (base + BitVec.ofNat 64 (site.offset + 5)) := by
  rw [(site.child_effect stage h.live edge).1, h.stack, BitVec.sub_sub]
  rfl

theorem initialized_prefix_site {profile base rights s words events}
    (h : Initialized profile base rights s words events) :
    UpdateSite s (initialized profile s words) .prefix (descriptorAddress s) :=
  ⟨.inl rfl, h.stack, h.live, by rw [HashCall.argumentTwo, h.stack, descriptorAddress]⟩

end Crypto.Ed25519.Hash.X86_64
