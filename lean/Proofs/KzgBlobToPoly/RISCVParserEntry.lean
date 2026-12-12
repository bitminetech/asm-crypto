import Proofs.KzgBlobToPoly.RISCVParser

set_option autoImplicit false

namespace Crypto.Kzg.BlobToPoly.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU)
open Crypto.Poly1305.RISCV64 (loaded)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside
  stackRegion stackRegion_valid stackRegion_slice stackRegion_aligned)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrFromDigest (radixSquared)
open Crypto.Kzg.FrMul (negInverse)
open Crypto.Kzg.FrSub (modulusWords)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)

structure AtParser {base : Addr} (c : Invocation base) (s : CPU) (i : Nat) : Prop where
  pc : s.pc = parserBase base
  stack : s.reg 2#5 = c.cpu.reg 2#5 - 112#64
  output : s.reg 11#5 = (valueArea (c.cpu.reg 12#5) c.n i).base
  input : s.reg 10#5 = (valueArea (c.cpu.reg 10#5) c.n i).base
  link : s.reg 1#5 = base + 54#64

structure ParserResources {base : Addr} (c : Invocation base) (s : CPU) : Prop where
  loaded : ∀ image, loaded (Image.bytes image) (Image.address base image) s
  executable : ∀ image, s.mem.canExec (Image.address base image) (imageArea base image).bytes = true
  stackRead : ∀ p, (stackArea c.cpu).Contains p → s.mem.canRead p 1 = true
  stackWrite : ∀ p, (stackArea c.cpu).Contains p → s.mem.canWrite p 1 = true
  outputWrite : ∀ p, (outputArea c.cpu c.n).Contains p → s.mem.canWrite p 1 = true
  inputRead : ∀ p, (inputArea c.cpu c.n).Contains p → s.mem.canRead p 1 = true
  poolRead : ∀ p, (poolArea base).Contains p → s.mem.canRead p 1 = true
  radixRead : ∀ p, (radixArea base).Contains p → s.mem.canRead p 1 = true
  radix : (readLimbs s.mem (radixArea base).base).value = radixSquared
  constants : readLimbs s.mem (poolArea base).base = modulusWords
  inverse : s.mem.read64 ((poolArea base).base + 32#64) = BitVec.ofNat 64 negInverse

theorem Invocation.stack_valid {base : Addr} (c : Invocation base) : (stackArea c.cpu).Valid :=
  stackRegion_valid _ _ c.stackRoom

theorem Invocation.count_fits {base : Addr} (c : Invocation base) : c.n < 2 ^ 64 :=
  BlobToPoly.count_fits c.outputValid

theorem Invocation.resources {base : Addr} (c : Invocation base) : ParserResources c c.cpu :=
  ⟨c.images, c.executable, c.stackRead, c.stackWrite, c.outputWrite, c.inputRead, c.poolRead, c.radixRead,
    c.radix, c.constants, c.inverse⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
def parser_passing {base : Addr} {c : Invocation base} {s : CPU} {i : Nat}
    (point : AtParser c s i) (index : i < c.n) (res : ParserResources c s) :
    Parser.Passing (parserBase base) s := by
  let area := stackArea c.cpu
  have childStack : Crypto.Kzg.FrFromBytes.RISCV64.stackRegion s = regionSlice area 0 224 := by
    change (⟨s.reg 2#5 - 224#64, 224⟩ : Region) = ⟨c.cpu.reg 2#5 - 336#64 + 0#64, 224⟩
    rw [point.stack, BitVec.sub_sub]
    simp only [BitVec.add_zero]; rfl
  have childOut : Crypto.Kzg.FrFromBytes.RISCV64.outputRegion s =
      valueArea (c.cpu.reg 12#5) c.n i := by
    unfold Crypto.Kzg.FrFromBytes.RISCV64.outputRegion
    rw [point.output]
    rfl
  have childIn : Crypto.Kzg.FrFromBytes.RISCV64.inputRegion s =
      valueArea (c.cpu.reg 10#5) c.n i := by
    unfold Crypto.Kzg.FrFromBytes.RISCV64.inputRegion
    rw [point.input]
    rfl
  have stackInside := fun p (hit : (Crypto.Kzg.FrFromBytes.RISCV64.stackRegion s).Contains p) =>
    regionSlice_inside area 0 224 c.stack_valid (by change 0 + 224 ≤ 336; decide) p (childStack ▸ hit)
  have inputInside := fun p (hit : (Crypto.Kzg.FrFromBytes.RISCV64.inputRegion s).Contains p) =>
    value_inside c.inputValid index p (childIn ▸ hit)
  have outputInside := fun p (hit : (Crypto.Kzg.FrFromBytes.RISCV64.outputRegion s).Contains p) =>
    value_inside c.outputValid index p (childOut ▸ hit)
  have impliesShared (p : Addr) (hit : (Parser.childScope (parserBase base) s).shared p) :
      (scope base c.cpu c.n).shared p := by
    rcases hit with ⟨tag, text⟩ | pool | radix | input
    · exact .inl ⟨.child tag, text⟩
    · exact .inr (.inl pool)
    · exact .inr (.inr (.inl radix))
    · exact .inr (.inr (.inr (.inl (inputInside p input))))
  have impliesExclusive (p : Addr) (hit : (Parser.childScope (parserBase base) s).exclusive p) :
      (scope base c.cpu c.n).exclusive p :=
    hit.elim (fun out => .inr (outputInside p out)) (fun stack => .inl (stackInside p stack))
  refine {
    pc := point.pc
    image := fun tag => res.loaded (.child tag)
    imageValid := fun tag => c.imageValid (.child tag)
    executable := fun tag => res.executable (.child tag)
    codeAlign := c.codeAlign (.child .parser)
    multiplyAlign := c.codeAlign (.child .multiply)
    stackAlign := ?_
    returnAlign := ?_
    radixAlign := c.radixAlign
    outputAlign := childOut.symm ▸ value_aligned _ _ _ c.outputAlign
    constantAlign := c.poolAlign
    stackRoom := ?_
    stackValid := childStack.symm ▸ regionSlice_valid area 0 224 c.stack_valid (by change 0 + 224 ≤ 336; decide)
    inputValid := childIn.symm ▸ value_valid c.inputValid index
    radixValid := c.radixValid
    outputValid := childOut.symm ▸ value_valid c.outputValid index
    constantValid := c.poolValid
    stackInput := fun p both => c.separated p (.inr (.inr (.inr (.inl (inputInside p both.2))))) (.inl (stackInside p both.1))
    outputInput := fun p both => c.separated p (.inr (.inr (.inr (.inl (inputInside p both.2))))) (.inr (outputInside p both.1))
    stackRadix := fun p both => c.separated p (.inr (.inr (.inl both.2))) (.inl (stackInside p both.1))
    stackOutput := fun p both => c.stackOutput p ⟨stackInside p both.1, outputInside p both.2⟩
    scopeSeparated := fun p read written => c.separated p (impliesShared p read) (impliesExclusive p written)
    readInput := fun p hit => res.inputRead p (inputInside p hit)
    readRadix := res.radixRead
    readConstants := res.poolRead
    readStack := fun p hit => res.stackRead p (stackInside p hit)
    writeStack := fun p hit => res.stackWrite p (stackInside p hit)
    writeOutput := fun p hit => res.outputWrite p (outputInside p hit)
    radix := res.radix
    constants := res.constants
    inverse := res.inverse
  }
  · rw [point.stack]
    exact stackRegion_aligned _ 112 c.stackAlign (by decide) (by have := c.stackRoom; omega)
  · rw [point.link, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64)]
    have even : base.toNat % 2 = 0 := c.codeAlign .wrapper
    rw [Nat.add_mod, even]
    decide
  · rw [point.stack, Crypto.Kzg.FrFromBytes.RISCV64.stack_sub 112 (by have := c.stackRoom; omega)]
    have := c.stackRoom
    omega

end Crypto.Kzg.BlobToPoly.RISCV64
