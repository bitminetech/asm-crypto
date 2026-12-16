import Proofs.KzgExtendedCells.RISCVTransform
import Proofs.KzgExtendedCells.Buffers
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.ExtendedCells.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint stackRegion stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.Fft (Request Layout)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.Keccak256 (byteLength)

open Crypto.Kzg.BatchInverse (slot)

structure EncoderEntry (base : Addr) (s u : CPU) (i : Nat) : Prop where
  fit : i < 8192
  pc : u.pc = encodeBase base
  link : u.reg 1#5 = base + 132#64
  stack : u.reg 2#5 = s.reg 2#5 - 112#64
  source : u.reg 10#5 = (slot (poly s) i).base
  target : u.reg 11#5 = (slot (output s) i).base
  fixed : ∀ p, fixedRegion base s p → u.mem.cells p = s.mem.cells p
  read : ∀ p, (scope base s).protected p → s.mem.canRead p 1 = true → u.mem.canRead p 1 = true
  write : ∀ p, (scope base s).protected p → s.mem.canWrite p 1 = true → u.mem.canWrite p 1 = true

variable {base : Addr} {s u : CPU} {i : Nat} (c : Invocation base s) (e : EncoderEntry base s u i)

theorem encoder_listed {r : Region} (hr : r ∈ encoderRegions base) : r ∈ constants base s :=
  fft_listed (by simp [fftRegions,hr])

theorem constants_listed : FrToBytes.RISCV64.constantsRegion (encodeBase base) ∈ constants base s :=
  encoder_listed (by simp [encoderRegions])

theorem encoder_image_listed (r : FrToBytes.RISCV64.Image) : FrToBytes.RISCV64.imageRegion (encodeBase base) r ∈ constants base s := by
  apply encoder_listed
  cases r with
  | wrapper => simp [encoderRegions]
  | child child => cases child <;> simp [encoderRegions]

theorem coeff_listed : coeff s ∈ constants base s := by simp [constants]

include e

theorem EncoderEntry.input_eq : FrToBytes.RISCV64.inputRegion u = slot (poly s) i := by
  rw [FrToBytes.RISCV64.inputRegion,e.source];rfl

theorem EncoderEntry.output_eq : FrToBytes.RISCV64.outputRegion u = slot (output s) i := by
  rw [FrToBytes.RISCV64.outputRegion,e.target];rfl

theorem EncoderEntry.stack_eq : FrToBytes.RISCV64.stackRegion u = regionSlice (frame s) 112 368 := by
  rw [frame,stackRegion_slice _ _ _ _ (by decide),FrToBytes.RISCV64.stackRegion,e.stack]
  simp only [BitVec.sub_sub]
  rfl

include c

theorem EncoderEntry.stack_valid : (FrToBytes.RISCV64.stackRegion u).Valid := by
  rw [e.stack_eq]
  exact Crypto.HMACSHA256.regionSlice_valid _ _ _ c.frame_valid (by change 112 + 368 ≤ 592;decide)

theorem EncoderEntry.stack_inside (p : Addr) (q : (FrToBytes.RISCV64.stackRegion u).Contains p) : (frame s).Contains p := by
  rw [e.stack_eq] at q
  exact regionSlice_inside _ _ _ c.frame_valid (by change 112 + 368 ≤ 592;decide) p q

theorem EncoderEntry.stack_away (p : Addr) (q : (saves s).Contains p) : ¬(FrToBytes.RISCV64.stackRegion u).Contains p := by
  rw [e.stack_eq]
  exact fun hit => regionSlices_disjoint (frame s) 112 368 480 112 c.frame_valid
    (by decide) (by change 480 + 112 ≤ 592;decide) p ⟨hit,q⟩

theorem EncoderEntry.input_inside (p : Addr) (q : (FrToBytes.RISCV64.inputRegion u).Contains p) : (poly s).Contains p := by
  rw [e.input_eq] at q
  exact slot_inside c.polyValid rfl e.fit p q

theorem EncoderEntry.output_inside (p : Addr) (q : (FrToBytes.RISCV64.outputRegion u).Contains p) : (output s).Contains p := by
  rw [e.output_eq] at q
  exact slot_inside c.outputValid rfl e.fit p q

theorem EncoderEntry.use (p : Addr) (q : (FrToBytes.RISCV64.scope (encodeBase base) u).exclusive p) :
    (scope base s).exclusive p := by
  rcases q with o | f
  · exact .inr (.inr (.inr (e.output_inside c p o)))
  · exact .inl (e.stack_inside c p f)

theorem EncoderEntry.protect (p : Addr) (q : (FrToBytes.RISCV64.scope (encodeBase base) u).protected p) :
    (scope base s).protected p := by
  have hold (r : Region) (l : r ∈ constants base s) (q : r.Contains p) : (scope base s).protected p := .inl (.inr (.inr (.inr ⟨r,l,q⟩)))
  rcases q with q | q
  · rcases q with ⟨r,q⟩ | q | q
    · exact hold _ (encoder_image_listed r) q
    · exact hold _ constants_listed q
    · exact .inr (.inr (.inr (.inl (e.input_inside c p q))))
  · exact .inr (e.use c p q)

end Crypto.Kzg.ExtendedCells.RISCV64
