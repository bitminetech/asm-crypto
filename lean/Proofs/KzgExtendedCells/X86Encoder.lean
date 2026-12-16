import Proofs.KzgExtendedCells.X86Transform
import Proofs.KzgExtendedCells.Buffers
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.ExtendedCells.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint stackRegion stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.Fft (Request Layout)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.Keccak256 (byteLength)

open Crypto.Kzg.BatchInverse (slot)

structure EncoderEntry (profile : Profile) (base : Val) (s u : Cpu) (i : Nat) : Prop where
  fit : i < 8192
  pc : u.rip = encodeBase base
  live : u.ms = none
  link : u.mem.readSize .q (u.regs.get .rsp) = base + 134#64
  stack : u.regs.get .rsp = childStack s
  source : u.regs.get .rdi = (slot (poly s) i).base
  target : u.regs.get .rsi = (slot (output s) i).base
  fixed : ∀ r ∈ fixedRegions profile base s, ∀ p, r.Contains p → u.mem.read p = s.mem.read p

variable {profile : Profile} {base : Val} {s u : Cpu} {i : Nat} (c : Invocation profile base s) (e : EncoderEntry profile base s u i)

theorem encoder_listed {r : Region} (hr : r ∈ encoderRegions base) : r ∈ fixedRegions profile base s :=
  fft_listed (by simp [fftRegions,hr])

theorem constants_listed : FrToBytes.X86_64.constantsRegion (encodeBase base) ∈ fixedRegions profile base s :=
  encoder_listed (by simp [encoderRegions])

theorem encoder_image_listed (r : FrToBytes.X86_64.Image) : FrToBytes.X86_64.imageRegion (encodeBase base) r ∈ fixedRegions profile base s := by
  apply encoder_listed
  cases r with
  | wrapper => simp [encoderRegions]
  | child child => cases child <;> simp [encoderRegions]

theorem coeff_listed : coeff s ∈ fixedRegions profile base s := by simp [fixedRegions]

include e

theorem EncoderEntry.input_eq : FrToBytes.X86_64.inputRegion u = slot (poly s) i := by
  rw [FrToBytes.X86_64.inputRegion,e.source];rfl

theorem EncoderEntry.output_eq : FrToBytes.X86_64.outputRegion u = slot (output s) i := by
  rw [FrToBytes.X86_64.outputRegion,e.target];rfl

theorem EncoderEntry.stack_eq : FrToBytes.X86_64.wideStack u = regionSlice (frame s) 96 240 := by
  rw [frame,stackRegion_slice _ _ _ _ (by decide),FrToBytes.X86_64.wideStack,FrCanonical.X86_64.stack,e.stack]
  simp only [childStack,BitVec.sub_sub]
  rfl

include c

theorem EncoderEntry.stack_valid : (FrToBytes.X86_64.wideStack u).Valid := by
  rw [e.stack_eq]
  exact Crypto.HMACSHA256.regionSlice_valid _ _ _ c.frame_valid (by change 96 + 240 ≤ 392;decide)

theorem EncoderEntry.stack_inside (p : Val) (q : (FrToBytes.X86_64.wideStack u).Contains p) : (frame s).Contains p := by
  rw [e.stack_eq] at q
  exact regionSlice_inside _ _ _ c.frame_valid (by change 96 + 240 ≤ 392;decide) p q

theorem EncoderEntry.stack_away (p : Val) (q : (outerSaves s).Contains p) : ¬(FrToBytes.X86_64.wideStack u).Contains p := by
  rw [e.stack_eq]
  exact fun hit => regionSlices_disjoint (frame s) 96 240 344 48 c.frame_valid
    (by decide) (by change 344 + 48 ≤ 392;decide) p ⟨hit,q⟩

theorem EncoderEntry.input_inside (p : Val) (q : (FrToBytes.X86_64.inputRegion u).Contains p) : (poly s).Contains p := by
  rw [e.input_eq] at q
  exact slot_inside c.polyValid rfl e.fit p q

theorem EncoderEntry.output_inside (p : Val) (q : (FrToBytes.X86_64.outputRegion u).Contains p) : (output s).Contains p := by
  rw [e.output_eq] at q
  exact slot_inside c.outputValid rfl e.fit p q

omit c e in
theorem owned_inside {u : Cpu} {p : Val} (q : (FrToBytes.X86_64.ownedStack u).Contains p) :
    (FrToBytes.X86_64.wideStack u).Contains p := by
  unfold Region.Contains FrToBytes.X86_64.ownedStack FrToBytes.X86_64.wideStack at *
  simp only at *
  omega

theorem EncoderEntry.link_held (p : Val) (q : (FrToBytes.X86_64.linkageRegion u).Contains p) : (frame s).Contains p := by
  apply c.link_in_frame
  rw [FrToBytes.X86_64.linkageRegion, FrCanonical.X86_64.stack, e.stack, ← child_link_base] at q
  exact q

theorem EncoderEntry.use (p : Val) (q : (FrToBytes.X86_64.scope (encodeBase base) u).exclusive p) :
    (scope profile base s).exclusive p := by
  rcases q with f | o
  · exact .inl (e.stack_inside c p (owned_inside f))
  · exact .inr (.inr (.inr (e.output_inside c p o)))

theorem EncoderEntry.protect (p : Val) (q : (FrToBytes.X86_64.scope (encodeBase base) u).protected p) :
    (scope profile base s).protected p := by
  have hold (r : Region) (l : r ∈ fixedRegions profile base s) (q : r.Contains p) : (scope profile base s).protected p := .inl ⟨r,l,q⟩
  rcases q with q | q
  · rcases q with ⟨r,q⟩ | q | q | q
    · exact hold _ (encoder_image_listed r) q
    · exact hold _ constants_listed q
    · exact .inr (.inl (e.link_held c p q))
    · exact .inr (.inr (.inr (.inl (e.input_inside c p q))))
  · exact .inr (e.use c p q)

end Crypto.Kzg.ExtendedCells.X86_64
