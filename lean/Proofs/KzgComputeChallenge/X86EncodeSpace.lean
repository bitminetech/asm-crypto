import Proofs.KzgExtendedCells.X86EncodeRun
import Proofs.KzgComputeChallenge.X86EncodeLaunch

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeChallenge.X86_64

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {rom : Region → Prop}

variable {profile : Profile} {base : Val} {s t u v : Cpu} {size tick : Nat}

variable {c : Invocation rom profile base s size} {d : Invocation rom profile base t size}

open Crypto.Kzg.FrToBytes.X86_64 (inputRegion outputRegion constantsRegion imageRegion)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside stackRegion_valid stackRegion_slice)

structure CoversEncode (rom : Region → Prop) (base : Val) : Prop where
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
    ∀ p, (Crypto.Kzg.FrToBytes.X86_64.ownedStack u).Contains p → (frame s).Contains p := by
  change ∀ p, (stackRegion (u.regs.get .rsp) 232).Contains p → _
  rw [args.stack]
  exact stack_child (used := 64) h.enough (by decide)

theorem separate (h : Parent s size) :
    (Crypto.Kzg.FrToBytes.X86_64.ownedStack u).Disjoint (localFrame s) := by
  change (stackRegion (u.regs.get .rsp) 232).Disjoint _
  rw [args.stack]
  exact stack_separate (used := 64) h.enough (by decide)

theorem wide : Crypto.Kzg.FrToBytes.X86_64.wideStack u = regionSlice (frame s) 2336 240 := by
  rw [frame,stackRegion_slice _ _ _ _ (by decide),Crypto.Kzg.FrToBytes.X86_64.wideStack,
    Crypto.Kzg.FrCanonical.X86_64.stack,args.stack]
  simp only [localStack,BitVec.sub_sub]
  rfl

variable (h : AtCall c u)
include h

theorem stack_valid : (Crypto.Kzg.FrToBytes.X86_64.wideStack u).Valid := by
  rw [args.wide]
  exact regionSlice_valid _ _ _ c.mapping.stackValid (by change 2336 + 240 ≤ 2632;decide)

theorem stack_inside : ∀ p, (Crypto.Kzg.FrToBytes.X86_64.wideStack u).Contains p → (frame s).Contains p := by
  rw [args.wide]
  exact regionSlice_inside _ _ _ c.mapping.stackValid (by change 2336 + 240 ≤ 2632;decide)

theorem stack_off {r : Region} (hr : rom r) : (Crypto.Kzg.FrToBytes.X86_64.wideStack u).Disjoint r :=
  fun p hit => c.mapping.constantsApart _ (rom_listed hr) p (.inl (args.stack_inside h p hit.1)) hit.2

theorem dest_off {r : Region} (hr : rom r) : (outputRegion u).Disjoint r := by
  rw [args.dest_area]
  exact fun p hit => c.mapping.constantsApart _ (rom_listed hr) p (.inr (.inr hit.1)) hit.2

theorem stack_input : (Crypto.Kzg.FrToBytes.X86_64.wideStack u).Disjoint (inputRegion u) := by
  rw [args.input_area]
  exact fun p hit => c.mapping.stackStorage p ⟨args.stack_inside h p hit.1,h.ready.digest_inside p hit.2⟩

theorem stack_dest : (Crypto.Kzg.FrToBytes.X86_64.wideStack u).Disjoint (outputRegion u) := by
  rw [args.dest_area]
  exact fun p hit => c.mapping.stackOutput p ⟨args.stack_inside h p hit.1,hit.2⟩

theorem dest_input : (outputRegion u).Disjoint (inputRegion u) := by
  rw [args.dest_area,args.input_area]
  exact fun p hit => h.ready.outputScratch p ⟨hit.1,h.ready.digest_inside p hit.2⟩

variable (cov : CoversEncode rom base)
include cov

theorem delegate : Delegated (scope rom profile base s size) (Crypto.Kzg.FrToBytes.X86_64.scope (encodeBase base) u) := by
  constructor
  · rintro p (⟨r,img⟩ | constants | link | input)
    · exact .inl (.inr ⟨_,rom_listed (cov.image r),img⟩)
    · exact .inl (.inr ⟨_,rom_listed cov.constants,constants⟩)
    · exact .inr (.inl (c.local_inside p (h.incoming_inside p link)))
    · rw [args.input_area] at input
      exact .inr (.inr (.inl (h.ready.digest_inside p input)))
  · rintro p (st | out)
    · exact .inl (args.inside h.parent p st)
    · rw [args.dest_area] at out
      exact .inr (.inr out)

#print axioms delegate
end EncodeArgs
end Crypto.Kzg.ComputeChallenge.X86_64
