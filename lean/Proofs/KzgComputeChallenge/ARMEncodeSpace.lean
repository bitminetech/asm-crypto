import Proofs.KzgExtendedCells.ARMEncodeRun
import Proofs.KzgComputeChallenge.ARMEncodeLaunch

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeChallenge.ARM64

open Arm64 (State)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {rom : Region → Prop}

variable {base : Word} {s t u v : State} {size tick : Nat}

variable {c : Invocation rom base s size} {d : Invocation rom base t size}

open Crypto.Kzg.FrToBytes.ARM64 (inputRegion outputRegion constantsRegion codeRegion canonicalRegion multiplyRegion)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside stackRegion_valid stackRegion_slice)

structure CoversEncode (rom : Region → Prop) (base : Word) : Prop where
  constants : rom (constantsRegion (encodeBase base))
  code : rom (Crypto.Kzg.FrToBytes.ARM64.codeRegion (encodeBase base))
  canonical : rom (canonicalRegion (encodeBase base))
  multiply : rom (multiplyRegion (encodeBase base))

namespace EncodeArgs

variable (args : EncodeArgs base s u size)
include args

theorem input_area : inputRegion u = (buffers s size).digest := by
  rw [inputRegion,args.input]
  rfl

theorem dest_area : outputRegion u = (buffers s size).output := by
  rw [outputRegion,args.dest]
  rfl

theorem inside (h : Parent s size) :
    ∀ p, (Crypto.Kzg.FrToBytes.ARM64.stackRegion u).Contains p → (frame s).Contains p := by
  change ∀ p, (stackRegion (u.sp) 256).Contains p → _
  rw [args.stack]
  exact stack_child (used := 96) h.enough (by decide)

theorem separate (h : Parent s size) :
    (Crypto.Kzg.FrToBytes.ARM64.stackRegion u).Disjoint (localFrame s) := by
  change (stackRegion (u.sp) 256).Disjoint _
  rw [args.stack]
  exact stack_separate (used := 96) h.enough (by decide)

variable (h : AtCall c u)
include h

theorem stack_valid : (Crypto.Kzg.FrToBytes.ARM64.stackRegion u).Valid := by
  exact stackRegion_valid _ 256 (Nat.le_trans (by decide) h.room)

theorem stack_inside : ∀ p, (Crypto.Kzg.FrToBytes.ARM64.stackRegion u).Contains p → (frame s).Contains p := by
  exact args.inside h.parent

theorem stack_off {r : Region} (hr : rom r) : (Crypto.Kzg.FrToBytes.ARM64.stackRegion u).Disjoint r :=
  fun p hit => c.mapping.constantsApart _ (rom_listed hr) p (.inl (args.stack_inside h p hit.1)) hit.2

theorem dest_off {r : Region} (hr : rom r) : (outputRegion u).Disjoint r := by
  rw [args.dest_area]
  exact fun p hit => c.mapping.constantsApart _ (rom_listed hr) p (.inr (.inr hit.1)) hit.2

theorem stack_input : (Crypto.Kzg.FrToBytes.ARM64.stackRegion u).Disjoint (inputRegion u) := by
  rw [args.input_area]
  exact fun p hit => c.mapping.stackStorage p ⟨args.stack_inside h p hit.1,h.ready.digest_inside p hit.2⟩

theorem stack_dest : (Crypto.Kzg.FrToBytes.ARM64.stackRegion u).Disjoint (outputRegion u) := by
  rw [args.dest_area]
  exact fun p hit => c.mapping.stackOutput p ⟨args.stack_inside h p hit.1,hit.2⟩

theorem dest_input : (outputRegion u).Disjoint (inputRegion u) := by
  rw [args.dest_area,args.input_area]
  exact fun p hit => h.ready.outputScratch p ⟨hit.1,h.ready.digest_inside p hit.2⟩

variable (cov : CoversEncode rom base)
include cov

theorem delegate : Delegated (scope rom base s size) (Crypto.Kzg.FrToBytes.ARM64.scope (encodeBase base) u) := by
  constructor
  · rintro p (code | canonical | multiply | constants | input)
    · exact .inl (.inr ⟨_,rom_listed cov.code,code⟩)
    · exact .inl (.inr ⟨_,rom_listed cov.canonical,canonical⟩)
    · exact .inl (.inr ⟨_,rom_listed cov.multiply,multiply⟩)
    · exact .inl (.inr ⟨_,rom_listed cov.constants,constants⟩)
    · rw [args.input_area] at input
      exact .inr (.inr (.inl (h.ready.digest_inside p input)))
  · rintro p (st | out)
    · exact .inl (args.inside h.parent p st)
    · rw [args.dest_area] at out
      exact .inr (.inr out)

#print axioms delegate
end EncodeArgs
end Crypto.Kzg.ComputeChallenge.ARM64
