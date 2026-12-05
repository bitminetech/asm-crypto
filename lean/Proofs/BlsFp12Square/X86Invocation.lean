import Proofs.BlsFp12Square.X86Linked
import Proofs.BlsFp12Square.Memory
import Proofs.BlsFp6Mul.X86Invocation

namespace Crypto.BlsFp12Square.X86_64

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
open Crypto.BlsFp12Mul (whole isCanonical coefficientAt)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)

def layout (s : Cpu) : Layout :=
  ⟨s.regs.get .rdi, s.regs.get .rsi, s.regs.get .rsp - 920#64,
    ⟨s.regs.get .rsp - 2072#64, 1152⟩⟩

def stack (s : Cpu) : Region := ⟨s.regs.get .rsp - 2072#64, 2072⟩
def link (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩

def text (s : Cpu) (i : Image) : Region := ⟨i.addr s, byteLength i.bytes⟩

def pool (s : Cpu) : Region := BlsFp6Mul.X86_64.pool (anchor s .multiply)

def parameters (s : Cpu) : BorrowScope where
  shared p := (∃ i : Image, (text s i).Contains p) ∨ (pool s).Contains p ∨
    (link s).Contains p ∨ ((whole (layout s).input).Contains p ∧ ¬(whole (layout s).result).Contains p)
  exclusive p := (whole (layout s).result).Contains p ∨ (stack s).Contains p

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
  outputValid : (whole (layout cpu).result).Valid
  inputValid : (whole (layout cpu).input).Valid
  stackValid : (stack cpu).Valid
  linkValid : (link cpu).Valid
  poolValid : (pool cpu).Valid
  stackCode : ∀ i : Image, (stack cpu).Disjoint (text cpu i)
  stackInput : (stack cpu).Disjoint (whole (layout cpu).input)
  stackOutput : (stack cpu).Disjoint (whole (layout cpu).result)
  stackLink : (stack cpu).Disjoint (link cpu)
  stackPool : (stack cpu).Disjoint (pool cpu)
  outputCode : ∀ i : Image, (whole (layout cpu).result).Disjoint (text cpu i)
  outputLink : (whole (layout cpu).result).Disjoint (link cpu)
  outputPool : (whole (layout cpu).result).Disjoint (pool cpu)
  inputAlias : (layout cpu).result = (layout cpu).input ∨
    (whole (layout cpu).result).Disjoint (whole (layout cpu).input)
  readInput : Read (whole (layout cpu).input) authority
  readStack : Read (stack cpu) authority
  writeStack : Write (stack cpu) authority
  readLink : Read (link cpu) authority
  readPool : Read (pool cpu) authority
  writeOutput : Write (whole (layout cpu).result) authority
  readOutput : Read (whole (layout cpu).result) authority
  inputCanonical : isCanonical (byteView cpu.mem) (layout cpu).input
  stackAligned : (cpu.regs.get .rsp).toNat % 16 = 8
  returnCanonical : X86.canonical (cpu.mem.readSize .q (link cpu).base) = true
  inputAligned : (layout cpu).input.toNat % 8 = 0
  outputAligned : (layout cpu).result.toNat % 8 = 0
  modulus : readWords (byteView cpu.mem) (pool cpu).base = modulusWords
  inverse : cpu.mem.readSize .q ((pool cpu).base + 48#64) = BitVec.ofNat 64 BlsFpMul.negInverse

theorem work_slice (s : Cpu) : workArea (layout s) = slice (stack s) 1152 864 := by
  change (⟨s.regs.get .rsp - 920#64, 864⟩ : Region) = ⟨s.regs.get .rsp - 2072#64 + 1152#64, 864⟩
  apply congrArg (fun x => Region.mk x 864)
  bv_omega

theorem child_slice (s : Cpu) : (layout s).child = slice (stack s) 0 1152 := by
  change (⟨s.regs.get .rsp - 2072#64, 1152⟩ : Region) = ⟨s.regs.get .rsp - 2072#64 + 0#64, 1152⟩
  rw [BitVec.add_zero]

theorem work_inside {base : Val} (c : Invocation base) (p : Val) :
    (workArea (layout c.cpu)).Contains p → (stack c.cpu).Contains p := by
  rw [work_slice]
  exact slice_inside _ _ _ c.stackValid (by change 1152+864 ≤ 2072; decide) (by decide) p

theorem child_inside {base : Val} (c : Invocation base) (p : Val) :
    (layout c.cpu).child.Contains p → (stack c.cpu).Contains p := by
  rw [child_slice]
  exact slice_inside _ _ _ c.stackValid (by change 1152 ≤ 2072; decide) (by decide) p

theorem valid_layout {base : Val} (c : Invocation base) : (layout c.cpu).Valid := by
  refine ⟨c.outputValid, c.inputValid, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [work_slice]
    exact slice_valid _ _ _ c.stackValid (by change 1152+864 ≤ 2072; decide) (by decide)
  · exact fun p h => c.stackInput p ⟨work_inside c p h.1, h.2⟩
  · exact fun p h => c.stackOutput p ⟨work_inside c p h.1, h.2⟩
  · rw [child_slice, work_slice]
    exact Crypto.BlsFp12Conjugate.slices_disjoint _ 0 1152 1152 864 c.stackValid
      (by decide) (by change 1152+864 ≤ 2072; decide) (by decide) (by decide)
  · exact fun p h => c.stackInput p ⟨child_inside c p h.1, h.2⟩
  · exact fun p h => c.stackOutput p ⟨child_inside c p h.1, h.2⟩

theorem code_held {base : Val} (c : Invocation base) : ImageBorrow c.cpu (parameters c.cpu) := by
  constructor
  intro i j fits
  exact Or.inl (Or.inl ⟨i, caller_region_contains_offset _ (c.codeValid i) _ fits⟩)

end Crypto.BlsFp12Square.X86_64
