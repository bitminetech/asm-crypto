import Proofs.BlsFp12CyclotomicSquare.X86Linked
import Proofs.BlsFp12CyclotomicSquare.Memory
import Proofs.BlsFp2Mul.X86Invocation

namespace Crypto.BlsFp12CyclotomicSquare.X86_64

open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64 (byteView)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.BlsFp6Neg (fullRegion)
open Crypto.BlsFpNeg (modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)

def layout (s : Cpu) : Layout :=
  ⟨s.regs.get .rdi, s.regs.get .rsi, s.regs.get .rsp - 824#64,
    ⟨s.regs.get .rsp - 1144#64, 320⟩⟩

def stack (s : Cpu) : Region := ⟨s.regs.get .rsp - 1144#64, 1144⟩
def link (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩

def text (s : Cpu) (i : Image) : Region := ⟨i.addr s, byteLength i.bytes⟩

def pool (s : Cpu) : Region := BlsFp2Mul.X86_64.poolRegion (anchor s .multiply)

def parameters (s : Cpu) : BorrowScope where
  shared p := (∃ i : Image, (text s i).Contains p) ∨ (pool s).Contains p ∨
    (link s).Contains p ∨ ((layout s).inPlace = false ∧ (layout s).inputRegion.Contains p)
  exclusive p := (layout s).resultRegion.Contains p ∨ (stack s).Contains p

structure Placed (s curr : Cpu) (auth : Authority) : Prop where
  image : ∀ i : Image, loaded i.bytes (i.addr s) curr
  exec : ∀ i : Image, CodeAuthority i.bytes (i.addr s) auth

abbrev Read (region : Region) (a : Authority) : Prop :=
  ∀ p, region.Contains p → X86.canonical p = true ∧ a.readable p

abbrev Write (region : Region) (a : Authority) : Prop :=
  ∀ p, region.Contains p → X86.canonical p = true ∧ a.writable p

structure Invocation (base : Val) where
  cpu : Cpu
  authority : Authority
  pc : cpu.rip = base
  live : cpu.ms = none
  placed : Placed cpu cpu authority
  permissions : ScopedAuthority (parameters cpu) authority
  wx : ∀ p, authority.executable p → ¬ authority.writable p
  codeValid : ∀ i : Image, (text cpu i).Valid
  resultValid : (layout cpu).resultRegion.Valid
  inputValid : (layout cpu).inputRegion.Valid
  stackValid : (stack cpu).Valid
  linkValid : (link cpu).Valid
  poolValid : (pool cpu).Valid
  stackCode : ∀ i : Image, (stack cpu).Disjoint (text cpu i)
  stackInput : (stack cpu).Disjoint (layout cpu).inputRegion
  stackResult : (stack cpu).Disjoint (layout cpu).resultRegion
  stackLink : (stack cpu).Disjoint (link cpu)
  stackPool : (stack cpu).Disjoint (pool cpu)
  resultCode : ∀ i : Image, (layout cpu).resultRegion.Disjoint (text cpu i)
  resultLink : (layout cpu).resultRegion.Disjoint (link cpu)
  resultPool : (layout cpu).resultRegion.Disjoint (pool cpu)
  compatible : (layout cpu).result = (layout cpu).input ∨
    (layout cpu).resultRegion.Disjoint (layout cpu).inputRegion
  readInput : Read (layout cpu).inputRegion authority
  readStack : Read (stack cpu) authority
  writeStack : Write (stack cpu) authority
  readLink : Read (link cpu) authority
  readPool : Read (pool cpu) authority
  writeResult : Write (layout cpu).resultRegion authority
  readResult : Read (layout cpu).resultRegion authority
  inputCanonical : ∀ i : Fin 6,
    (readFp2 (byteView cpu.mem) ((Operand.input i).address (layout cpu))).canonical
  stackAligned : (cpu.regs.get .rsp).toNat % 16 = 8
  returnCanonical : X86.canonical (cpu.mem.readSize .q (link cpu).base) = true
  inputAligned : (layout cpu).input.toNat % 8 = 0
  resultAligned : (layout cpu).result.toNat % 8 = 0
  modulus : readWords (byteView cpu.mem) (pool cpu).base = modulusWords
  inverse : cpu.mem.readSize .q ((pool cpu).base + 48#64) = BitVec.ofNat 64 BlsFpMul.negInverse

theorem work_slice (s : Cpu) : (layout s).workRegion = slice (stack s) 320 768 := by
  change (⟨s.regs.get .rsp - 824#64, 768⟩ : Region) = ⟨s.regs.get .rsp - 1144#64 + 320#64, 768⟩
  apply congrArg (fun x => Region.mk x 768)
  bv_omega

theorem child_slice (s : Cpu) : (layout s).child = slice (stack s) 0 320 := by
  change (⟨s.regs.get .rsp - 1144#64, 320⟩ : Region) = ⟨s.regs.get .rsp - 1144#64 + 0#64, 320⟩
  rw [BitVec.add_zero]

theorem work_inside {base : Val} (c : Invocation base) (p : Val) :
    ((layout c.cpu).workRegion).Contains p → (stack c.cpu).Contains p := by
  rw [work_slice]
  exact slice_inside _ _ _ c.stackValid (by change 320+768 ≤ 1144; decide) (by decide) p

theorem child_inside {base : Val} (c : Invocation base) (p : Val) :
    (layout c.cpu).child.Contains p → (stack c.cpu).Contains p := by
  rw [child_slice]
  exact slice_inside _ _ _ c.stackValid (by change 320 ≤ 1144; decide) (by decide) p

theorem valid_layout {base : Val} (c : Invocation base) : (layout c.cpu).Valid := by
  refine ⟨c.resultValid, c.inputValid, ?_, c.compatible, ?_, ?_, ?_, ?_, ?_⟩
  · rw [work_slice]
    exact slice_valid _ _ _ c.stackValid (by change 320 + 768 ≤ 1144; decide) (by decide)
  · exact fun p both => c.stackResult p ⟨work_inside c p both.1, both.2⟩
  · exact fun p both => c.stackInput p ⟨work_inside c p both.1, both.2⟩
  · exact fun p both => c.stackResult p ⟨child_inside c p both.1, both.2⟩
  · exact fun p both => c.stackInput p ⟨child_inside c p both.1, both.2⟩
  · rw [child_slice, work_slice]
    exact Crypto.BlsFp12Conjugate.slices_disjoint _ 0 320 320 768 c.stackValid
      (by decide) (by change 320 + 768 ≤ 1144; decide) (by decide) (by decide)

theorem code_held {base : Val} (c : Invocation base) : ImageBorrow c.cpu (parameters c.cpu) := by
  constructor
  intro i j fits
  exact Or.inl (Or.inl ⟨i, caller_region_contains_offset _ (c.codeValid i) _ fits⟩)

end Crypto.BlsFp12CyclotomicSquare.X86_64
