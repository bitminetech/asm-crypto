import Proofs.BlsFp6Mul.X86Linked
import Proofs.BlsFp6Mul.EthLibAdapter

namespace Crypto.BlsFp6Mul.X86_64

open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64 (byteView)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.BlsFp6Neg (readFp6 fullRegion fp2Region)
open Crypto.BlsFpNeg (modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)

def text (s : Cpu) (i : Image) : Region := ⟨i.addr s, byteLength i.bytes⟩

def pool (s : Cpu) : Region := ⟨(anchor s .multiply).rip + 58848#64, 56⟩

def parameters (s : Cpu) : BorrowScope where
  shared p := (∃ i : Image, (text s i).Contains p) ∨ (pool s).Contains p ∨
    (link s).Contains p ∨ (((fullRegion (layout s).left).Contains p ∨
      (fullRegion (layout s).right).Contains p) ∧ ¬(fullRegion (layout s).result).Contains p)
  exclusive p := (fullRegion (layout s).result).Contains p ∨ (stack s).Contains p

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
  outputValid : (fullRegion (layout cpu).result).Valid
  leftValid : (fullRegion (layout cpu).left).Valid
  rightValid : (fullRegion (layout cpu).right).Valid
  stackValid : (stack cpu).Valid
  linkValid : (link cpu).Valid
  poolValid : (pool cpu).Valid
  stackCode : ∀ i : Image, (stack cpu).Disjoint (text cpu i)
  stackLeft : (stack cpu).Disjoint (fullRegion (layout cpu).left)
  stackRight : (stack cpu).Disjoint (fullRegion (layout cpu).right)
  stackOutput : (stack cpu).Disjoint (fullRegion (layout cpu).result)
  stackLink : (stack cpu).Disjoint (link cpu)
  stackPool : (stack cpu).Disjoint (pool cpu)
  outputCode : ∀ i : Image, (fullRegion (layout cpu).result).Disjoint (text cpu i)
  outputLink : (fullRegion (layout cpu).result).Disjoint (link cpu)
  outputPool : (fullRegion (layout cpu).result).Disjoint (pool cpu)
  leftAlias : (layout cpu).result = (layout cpu).left ∨
    (fullRegion (layout cpu).result).Disjoint (fullRegion (layout cpu).left)
  rightAlias : (layout cpu).result = (layout cpu).right ∨
    (fullRegion (layout cpu).result).Disjoint (fullRegion (layout cpu).right)
  readLeft : Read (fullRegion (layout cpu).left) authority
  readRight : Read (fullRegion (layout cpu).right) authority
  readStack : Read (stack cpu) authority
  writeStack : Write (stack cpu) authority
  readLink : Read (link cpu) authority
  readPool : Read (pool cpu) authority
  writeOutput : Write (fullRegion (layout cpu).result) authority
  leftCanonical : Crypto.BlsFp6Mul.canonical (readFp6 (byteView cpu.mem) (layout cpu).left).bytes
  rightCanonical : Crypto.BlsFp6Mul.canonical (readFp6 (byteView cpu.mem) (layout cpu).right).bytes
  stackAligned : (cpu.regs.get .rsp).toNat % 16 = 8
  returnCanonical : X86.canonical (cpu.mem.readSize .q (link cpu).base) = true
  leftAligned : (layout cpu).left.toNat % 8 = 0
  rightAligned : (layout cpu).right.toNat % 8 = 0
  outputAligned : (layout cpu).result.toNat % 8 = 0
  modulus : readWords (byteView cpu.mem) (pool cpu).base = modulusWords
  inverse : cpu.mem.readSize .q ((pool cpu).base + 48#64) = BitVec.ofNat 64 BlsFpMul.negInverse

theorem work_slice (s : Cpu) : workRegion (layout s) = slice (stack s) 320 768 := by
  change (⟨s.regs.get .rsp - 824#64, 768⟩ : Region) = ⟨s.regs.get .rsp - 1144#64 + 320#64, 768⟩
  congr 1
  bv_omega

theorem child_slice (s : Cpu) : (layout s).child = slice (stack s) 0 320 := by
  change (⟨s.regs.get .rsp - 1144#64, 320⟩ : Region) = ⟨s.regs.get .rsp - 1144#64 + 0#64, 320⟩
  rw [BitVec.add_zero]

theorem work_inside {base : Val} (c : Invocation base) (p : Val) :
    (workRegion (layout c.cpu)).Contains p → (stack c.cpu).Contains p := by
  rw [work_slice]
  exact slice_inside _ _ _ c.stackValid (by change 320+768 ≤ 1144; decide) (by decide) p

theorem child_inside {base : Val} (c : Invocation base) (p : Val) :
    (layout c.cpu).child.Contains p → (stack c.cpu).Contains p := by
  rw [child_slice]
  exact slice_inside _ _ _ c.stackValid (by change 320 ≤ 1144; decide) (by decide) p

theorem valid_layout {base : Val} (c : Invocation base) : (layout c.cpu).Valid := by
  refine ⟨c.outputValid, c.leftValid, c.rightValid, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [work_slice]
    exact slice_valid _ _ _ c.stackValid (by change 320+768 ≤ 1144; decide) (by decide)
  · exact fun p h => c.stackLeft p ⟨work_inside c p h.1, h.2⟩
  · exact fun p h => c.stackRight p ⟨work_inside c p h.1, h.2⟩
  · exact fun p h => c.stackOutput p ⟨work_inside c p h.1, h.2⟩
  · rw [child_slice, work_slice]
    exact Crypto.BlsFp12Conjugate.slices_disjoint _ 0 320 320 768 c.stackValid
      (by decide) (by change 320+768 ≤ 1144; decide) (by decide) (by decide)
  · exact fun p h => c.stackLeft p ⟨child_inside c p h.1, h.2⟩
  · exact fun p h => c.stackRight p ⟨child_inside c p h.1, h.2⟩

theorem code_held {base : Val} (c : Invocation base) : ImageBorrow c.cpu (parameters c.cpu) := by
  constructor
  intro i j fits
  exact Or.inl (Or.inl ⟨i, caller_region_contains_offset _ (c.codeValid i) _ fits⟩)

end Crypto.BlsFp6Mul.X86_64
