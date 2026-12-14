import Proofs.BlsFp12CyclotomicSquareStandard.X86Entry
import Proofs.BlsFp6Mul.X86Context

namespace Crypto.BlsFp12CyclotomicSquareStandard.X86_64

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside frame_base_end)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.BlsFp6Mul.X86_64 (byte_from_cells)

structure Context (origin s : Cpu) : Prop where
  mapped : ∀ i : Image, loaded i.bytes (i.address origin) s
  constants : ∀ p, constants origin p → (byteView s.mem).cells p = (byteView origin.mem).cells p

theorem Context.initial {base : Val} (c : Invocation base) : Context c.cpu c.cpu :=
  ⟨c.codeLoaded, fun _ _ => rfl⟩

theorem Context.advance {base : Val} {c : Invocation base} {s t : Cpu}
    (h : Context c.cpu s)
    (held : ∀ p, ¬(scope c.cpu).exclusive p → (byteView t.mem).cells p = (byteView s.mem).cells p) :
    Context c.cpu t := by
  refine ⟨?_, ?_⟩
  · intro image i fits
    have keep := held (image.address c.cpu + BitVec.ofNat 64 i) (fun written =>
      c.separated _ written (.inl ⟨image, caller_region_contains_offset _ (c.codeValid image) i fits⟩))
    exact (congrArg UInt8.ofBitVec (byte_from_cells keep)).trans (h.mapped image i fits)
  · intro p inside
    exact (held p (fun written => c.separated p written (.inr (.inl inside)))).trans (h.constants p inside)

theorem link_slice {origin s : Cpu} {site : Site} {off : Nat} (entry : Entered origin s site off) :
    (⟨s.regs.get .rsp, 8⟩ : Region) = regionSlice (frame origin) 1160 8 := by
  rw [entry.sp]
  change (⟨origin.regs.get .rsp - 536#64 - 8#64, 8⟩ : Region) =
    ⟨origin.regs.get .rsp - 1704#64 + 1160#64, 8⟩
  have same (sp : Val) : sp - 536#64 - 8#64 = sp - 1704#64 + 1160#64 := by bv_omega
  exact congrArg (fun p => Region.mk p 8) (same (origin.regs.get .rsp))

theorem link_inside {base : Val} {c : Invocation base} {s : Cpu} {site : Site} {off : Nat}
    (entry : Entered c.cpu s site off) (p : Val) (owns : (⟨s.regs.get .rsp, 8⟩ : Region).Contains p) :
    (layout c.cpu).child.Contains p := by
  rw [link_slice entry] at owns
  rw [child_slice]
  have loc : regionSlice (frame c.cpu) 1160 8 = regionSlice (regionSlice (frame c.cpu) 0 1168) 1160 8 := by
    change Region.mk _ _ = Region.mk _ _
    simp only [regionSlice, BitVec.add_zero]
  rw [loc] at owns
  exact regionSlice_inside _ _ _
    (regionSlice_valid _ _ _ (frame_valid c) (by change 1168 ≤ 1704; decide))
    (by change 1160 + 8 ≤ 1168; decide) _ owns

theorem call_outside {base : Val} {c : Invocation base} {s : Cpu} {site : Site} {off : Nat}
    {events} (call : Dispatch c s site off events) (p : Val) (away : ¬(layout c.cpu).child.Contains p) :
    (byteView (entered c.cpu s site off).mem).cells p = (byteView s.mem).cells p := by
  let child := entered c.cpu s site off
  have valid : (⟨child.regs.get .rsp, 8⟩ : Region).Valid := by
    rw [link_slice call.child]
    exact regionSlice_valid _ _ _ (frame_valid c) (by change 1160 + 8 ≤ 1704; decide)
  have covered : ¬(⟨child.regs.get .rsp, 8⟩ : Region).Contains p :=
    fun hit => away (link_inside (c := c) call.child p hit)
  have changed := Crypto.HMACSHA256.X86_64.store64_outside s.mem (child.regs.get .rsp)
    (resume off c.cpu.rip) p (caller_outside_delta _ valid p covered)
  rw [call.memory]
  exact congrArg (fun value => some (none, value)) changed

end Crypto.BlsFp12CyclotomicSquareStandard.X86_64
