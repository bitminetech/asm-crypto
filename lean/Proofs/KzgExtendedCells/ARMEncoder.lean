import Proofs.KzgExtendedCells.ARMTransform
import Proofs.KzgExtendedCells.Buffers
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.ExtendedCells.ARM64
open Arm64 (State)
open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint stackRegion stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.Fft (Request Layout)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.Keccak256 (byteLength)

open Crypto.Kzg.BatchInverse (slot)

structure EncoderEntry (base : Word) (s u : State) (i : Nat) : Prop where
  fit : i < 8192
  pc : u.pc = encodeBase base
  live : u.status = .Running
  link : u.readReg64 .lr = base + 148#64
  stack : u.sp = localStack s
  source : u.readReg64 .x0 = (slot (poly s) i).base
  target : u.readReg64 .x1 = (slot (output s) i).base
  fixed : ∀ r ∈ fixedRegions base s, ∀ p, r.Contains p → u.mem.cells p = s.mem.cells p
  read : ∀ p, (scope base s).protected p → s.mem.canRead p 1 = true → u.mem.canRead p 1 = true
  write : ∀ p, (scope base s).protected p → s.mem.canWrite p 1 = true → u.mem.canWrite p 1 = true

variable {base : Word} {s u : State} {i : Nat} (c : Invocation base s) (e : EncoderEntry base s u i)

theorem encoder_listed {r : Region} (hr : r ∈ encoderRegions base) : r ∈ fixedRegions base s :=
  fft_listed (by simp [fftRegions,hr])

theorem constants_listed : FrToBytes.ARM64.constantsRegion (encodeBase base) ∈ fixedRegions base s :=
  encoder_listed (by simp [encoderRegions])

theorem coeff_listed : coeff s ∈ fixedRegions base s := by simp [fixedRegions]

include e

theorem EncoderEntry.input_eq : FrToBytes.ARM64.inputRegion u = slot (poly s) i := by
  rw [FrToBytes.ARM64.inputRegion,e.source];rfl

theorem EncoderEntry.output_eq : FrToBytes.ARM64.outputRegion u = slot (output s) i := by
  rw [FrToBytes.ARM64.outputRegion,e.target];rfl

theorem EncoderEntry.stack_eq : FrToBytes.ARM64.stackRegion u = regionSlice (frame s) 112 256 := by
  rw [frame,stackRegion_slice _ _ _ _ (by decide),FrToBytes.ARM64.stackRegion,e.stack]
  simp only [localStack,BitVec.sub_sub]
  rfl

include c

theorem EncoderEntry.stack_valid : (FrToBytes.ARM64.stackRegion u).Valid := by
  rw [e.stack_eq]
  exact Crypto.HMACSHA256.regionSlice_valid _ _ _ c.frame_valid (by change 112 + 256 ≤ 464;decide)

theorem EncoderEntry.stack_inside (p : Word) (q : (FrToBytes.ARM64.stackRegion u).Contains p) : (frame s).Contains p := by
  rw [e.stack_eq] at q
  exact regionSlice_inside _ _ _ c.frame_valid (by change 112 + 256 ≤ 464;decide) p q

theorem EncoderEntry.stack_away (p : Word) (q : (savedArea s).Contains p) : ¬(FrToBytes.ARM64.stackRegion u).Contains p := by
  rw [e.stack_eq]
  exact fun hit => regionSlices_disjoint (frame s) 112 256 368 96 c.frame_valid
    (by decide) (by change 368 + 96 ≤ 464;decide) p ⟨hit,q⟩

theorem EncoderEntry.input_inside (p : Word) (q : (FrToBytes.ARM64.inputRegion u).Contains p) : (poly s).Contains p := by
  rw [e.input_eq] at q
  exact slot_inside c.polyValid rfl e.fit p q

theorem EncoderEntry.output_inside (p : Word) (q : (FrToBytes.ARM64.outputRegion u).Contains p) : (output s).Contains p := by
  rw [e.output_eq] at q
  exact slot_inside c.outputValid rfl e.fit p q

theorem EncoderEntry.use (p : Word) (q : (FrToBytes.ARM64.scope (encodeBase base) u).exclusive p) :
    (scope base s).exclusive p := by
  rcases q with f | o
  · exact .inl (e.stack_inside c p f)
  · exact .inr (.inr (.inr (e.output_inside c p o)))

theorem EncoderEntry.protect (p : Word) (q : (FrToBytes.ARM64.scope (encodeBase base) u).protected p) :
    (scope base s).protected p := by
  have hold (r : Region) (l : r ∈ fixedRegions base s) (q : r.Contains p) : (scope base s).protected p := .inl ⟨r,l,q⟩
  rcases q with q | q
  · rcases q with q | q | q | q | q
    · exact hold _ (encoder_listed (by simp [encoderRegions])) q
    · exact hold _ (encoder_listed (by simp [encoderRegions])) q
    · exact hold _ (encoder_listed (by simp [encoderRegions])) q
    · exact hold _ constants_listed q
    · exact .inr (.inr (.inr (.inl (e.input_inside c p q))))
  · exact .inr (e.use c p q)

end Crypto.Kzg.ExtendedCells.ARM64
