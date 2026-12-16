import Proofs.KzgExtendedCells.RISCVEncodeRun
import Proofs.KzgComputeChallenge.RISCVEncodeLaunch

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeChallenge.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {rom : Region → Prop}

variable {base : Addr} {s t u v : CPU} {size tick : Nat}

variable {c : Invocation rom base s size} {d : Invocation rom base t size}

open Crypto.Kzg.FrToBytes.RISCV64 (inputRegion outputRegion constantsRegion imageRegion)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside stackRegion_valid stackRegion_slice)

structure CoversEncode (rom : Region → Prop) (base : Addr) : Prop where
  constants : rom (constantsRegion (encodeBase base))
  image : ∀ r, rom (imageRegion (encodeBase base) r)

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
    ∀ p, (Crypto.Kzg.FrToBytes.RISCV64.stackRegion u).Contains p → (frame s).Contains p := by
  change ∀ p, (stackRegion (u.reg 2#5) 368).Contains p → _
  rw [args.stack]
  exact stack_child (used := 112) h.enough (by decide)

theorem separate (h : Parent s size) :
    (Crypto.Kzg.FrToBytes.RISCV64.stackRegion u).Disjoint (localFrame s) := by
  change (stackRegion (u.reg 2#5) 368).Disjoint _
  rw [args.stack]
  exact stack_separate (used := 112) h.enough (by decide)

variable (h : AtCall c u)
include h

theorem stack_valid : (Crypto.Kzg.FrToBytes.RISCV64.stackRegion u).Valid := by
  exact stackRegion_valid _ 368 (Nat.le_trans (by decide) h.room)

theorem stack_inside : ∀ p, (Crypto.Kzg.FrToBytes.RISCV64.stackRegion u).Contains p → (frame s).Contains p := by
  exact args.inside h.parent

theorem stack_off {r : Region} (hr : rom r) : (Crypto.Kzg.FrToBytes.RISCV64.stackRegion u).Disjoint r :=
  fun p hit => c.mapping.constantsApart _ (rom_listed hr) p (.inl (args.stack_inside h p hit.1)) hit.2

theorem dest_off {r : Region} (hr : rom r) : (outputRegion u).Disjoint r := by
  rw [args.dest_area]
  exact fun p hit => c.mapping.constantsApart _ (rom_listed hr) p (.inr (.inr hit.1)) hit.2

theorem stack_input : (Crypto.Kzg.FrToBytes.RISCV64.stackRegion u).Disjoint (inputRegion u) := by
  rw [args.input_area]
  exact fun p hit => c.mapping.stackStorage p ⟨args.stack_inside h p hit.1,h.ready.digest_inside p hit.2⟩

theorem stack_dest : (Crypto.Kzg.FrToBytes.RISCV64.stackRegion u).Disjoint (outputRegion u) := by
  rw [args.dest_area]
  exact fun p hit => c.mapping.stackOutput p ⟨args.stack_inside h p hit.1,hit.2⟩

theorem dest_input : (outputRegion u).Disjoint (inputRegion u) := by
  rw [args.dest_area,args.input_area]
  exact fun p hit => h.ready.outputScratch p ⟨hit.1,h.ready.digest_inside p hit.2⟩

variable (cov : CoversEncode rom base)
include cov

theorem delegate : Delegated (scope rom base s size) (Crypto.Kzg.FrToBytes.RISCV64.scope (encodeBase base) u) := by
  constructor
  · rintro p (⟨r,img⟩ | constants | input)
    · exact .inl (.inr ⟨_,rom_listed (cov.image r),img⟩)
    · exact .inl (.inr ⟨_,rom_listed cov.constants,constants⟩)
    · rw [args.input_area] at input
      exact .inr (.inr (.inl (h.ready.digest_inside p input)))
  · rintro p (out | st)
    · rw [args.dest_area] at out
      exact .inr (.inr out)
    · exact .inl (args.inside h.parent p st)

theorem separated : ∀ p, (Crypto.Kzg.FrToBytes.RISCV64.scope (encodeBase base) u).shared p →
    ¬(Crypto.Kzg.FrToBytes.RISCV64.scope (encodeBase base) u).exclusive p := by
  rintro p (⟨r,img⟩ | const | input) own
  · exact c.mapping.constantsApart _ (rom_listed (cov.image r)) p ((args.delegate h cov).exclusive p own) img
  · exact c.mapping.constantsApart _ (rom_listed cov.constants) p ((args.delegate h cov).exclusive p own) const
  · rcases own with dest | stack
    · exact args.dest_input h p ⟨dest,input⟩
    · exact args.stack_input h p ⟨stack,input⟩

#print axioms delegate
end EncodeArgs
end Crypto.Kzg.ComputeChallenge.RISCV64
