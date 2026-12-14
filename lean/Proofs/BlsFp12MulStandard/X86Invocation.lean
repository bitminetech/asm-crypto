import Proofs.BlsFp6SubStandard.X86Resources
import Proofs.BlsFp6AddStandard.X86Resources
import Proofs.BlsFp6MulVStandard.X86Invocation
import Proofs.BlsFp6MulStandard.X86Invocation
import Proofs.BlsFp12MulStandard.X86Linked
import Proofs.BlsFp6Inverse.X86Invocation
import Proofs.BlsFp12MulStandard.Flow
import Proofs.BlsFp6Mul.X86Invocation

namespace Crypto.BlsFp12MulStandard.X86_64

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64 (byteView)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint stackRegion_valid)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFpNeg (modulusWords)

def incoming (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩

def product (s : Cpu) := anchor s x86MulDelta

inductive LocalPool where
  | add | subtract | rotate (hi : Bool)

def localPool (s : Cpu) : LocalPool → Region
  | .subtract => BlsFp6SubStandard.X86_64.pool hasADX (anchor s (if hasADX then x86ShaSubDelta else x86SubDelta)).rip
  | .add => BlsFp6AddStandard.X86_64.pool hasADX (anchor s (if hasADX then x86ShaAddDelta else x86AddDelta)).rip
  | .rotate hi => BlsFp6MulVStandard.X86_64.modulusPool hasADX (anchor s x86RotateDelta) hi

def arithmeticPool (s : Cpu) :=
  BlsFp6MulStandard.X86_64.arithmeticPool (product s)

def constants (s : Cpu) (p : Val) : Prop :=
  BlsFp6MulStandard.X86_64.constants (product s) p ∨ ∃ op, (localPool s op).Contains p

def inputArea (s : Cpu) : Region := (layout s).region .input
def otherArea (s : Cpu) : Region := (layout s).region .other
def outputArea (s : Cpu) : Region := (layout s).region .result

def scope (s : Cpu) : BorrowScope where
  shared p := (∃ image : Image, (image.region s).Contains p) ∨ constants s p ∨
    (incoming s).Contains p ∨ ((inputArea s).Contains p ∨ (otherArea s).Contains p)
  exclusive p := (outputArea s).Contains p ∨ (frame s).Contains p

abbrev Read := Crypto.BlsFp6Mul.X86_64.Read
abbrev Write := Crypto.BlsFp6Mul.X86_64.Write

structure Invocation (base : Val) where
  cpu : Cpu
  authority : Authority
  pc : cpu.rip = base
  live : cpu.ms = none
  codeLoaded : ∀ i : Image, loaded i.bytes (i.address cpu) cpu
  codeRights : ∀ i : Image, CodeAuthority i.bytes (i.address cpu) authority
  codeValid : ∀ i : Image, (i.region cpu).Valid
  permissions : ScopedAuthority (scope cpu) authority
  wx : ∀ p, authority.executable p → ¬authority.writable p
  stackAvailable : stackBytes ≤ (cpu.regs.get .rsp).toNat
  stackAligned : (cpu.regs.get .rsp).toNat % 16 = 8
  inputAligned : ((layout cpu).base .input).toNat % 8 = 0
  otherAligned : ((layout cpu).base .other).toNat % 8 = 0
  outputAligned : ((layout cpu).base .result).toNat % 8 = 0
  inputValid : (inputArea cpu).Valid
  otherValid : (otherArea cpu).Valid
  outputValid : (outputArea cpu).Valid
  incomingValid : (incoming cpu).Valid
  arithmeticValid : ∀ op, (arithmeticPool cpu op).Valid
  arithmeticMatch : ∀ op, readLimbs cpu.mem (arithmeticPool cpu op).base = modulusWords
  arithmeticInverse : cpu.mem.readSize .q ((arithmeticPool cpu .multiply).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  localExtent : ∀ op, (localPool cpu op).Valid
  localAligned : ∀ op, (localPool cpu op).base.toNat % 8 = 0
  localMatch : ∀ op, readLimbs cpu.mem (localPool cpu op).base = modulusWords
  inputOutput : (inputArea cpu).Disjoint (outputArea cpu)
  otherOutput : (otherArea cpu).Disjoint (outputArea cpu)
  inputStack : (inputArea cpu).Disjoint (frame cpu)
  otherStack : (otherArea cpu).Disjoint (frame cpu)
  outputStack : (outputArea cpu).Disjoint (frame cpu)
  separated : ∀ p, (scope cpu).exclusive p → ¬(scope cpu).shared p
  canonicalTarget : ∀ stage ∈ stages, canonical (callee stage.1 base) = true
  canonicalLink : ∀ stage ∈ stages, canonical (resume stage.2 base) = true
  returnCanonical : canonical (cpu.mem.readSize .q (incoming cpu).base) = true
  readInput : Read (inputArea cpu) authority
  readOther : Read (otherArea cpu) authority
  readStack : Read (frame cpu) authority
  writeStack : Write (frame cpu) authority
  readOutput : Read (outputArea cpu) authority
  writeOutput : Write (outputArea cpu) authority
  readIncoming : Read (incoming cpu) authority
  readConstants : ∀ p, constants cpu p → canonical p = true ∧ authority.readable p
  canonicalInput : ∀ i : Fin 2, (coefficients (layout cpu) (byteView cpu.mem) .input i).canonical
  canonicalOther : ∀ i : Fin 2, (coefficients (layout cpu) (byteView cpu.mem) .other i).canonical

theorem frame_valid {base : Val} (c : Invocation base) : (frame c.cpu).Valid :=
  stackRegion_valid _ _ c.stackAvailable

theorem work_slice (s : Cpu) : (layout s).region .scratch = regionSlice (frame s) 1712 576 := by
  have address : s.regs.get .rsp - 1208#64 = s.regs.get .rsp - 2920#64 + 1712#64 := by bv_omega
  exact congrArg (fun p => Region.mk p 576) address

theorem sums_slice (s : Cpu) :
    (layout s).region .sums = regionSlice (frame s) 2288 576 := by
  have address : s.regs.get .rsp - 1208#64 + 576#64 = s.regs.get .rsp - 2920#64 + 2288#64 := by bv_omega
  exact congrArg (fun p => Region.mk p 576) address

theorem child_slice (s : Cpu) : (layout s).child = regionSlice (frame s) 0 1712 := by
  change _ = (⟨(frame s).base + 0#64, 1712⟩ : Region)
  rw [BitVec.add_zero]
  rfl

theorem work_inside {base : Val} (c : Invocation base) (p : Val)
    (held : ((layout c.cpu).region .scratch).Contains p) : (frame c.cpu).Contains p := by
  rw [work_slice] at held
  exact regionSlice_inside _ _ _ (frame_valid c) (by change 1712 + 576 ≤ 2920; decide) p held

theorem sums_inside {base : Val} (c : Invocation base) (p : Val)
    (held : ((layout c.cpu).region .sums).Contains p) : (frame c.cpu).Contains p := by
  rw [sums_slice] at held
  exact regionSlice_inside _ _ _ (frame_valid c) (by change 2288 + 576 ≤ 2920; decide) p held

theorem child_inside {base : Val} (c : Invocation base) (p : Val)
    (held : (layout c.cpu).child.Contains p) : (frame c.cpu).Contains p := by
  rw [child_slice] at held
  exact regionSlice_inside _ _ _ (frame_valid c) (by change 1712 ≤ 2920; decide) p held

theorem valid_layout {base : Val} (c : Invocation base) : (layout c.cpu).Valid := by
  refine ⟨?_, ?_, ?_⟩
  · intro g
    cases g
    · exact c.inputValid
    · exact c.otherValid
    · rw [work_slice]
      exact regionSlice_valid _ _ _ (frame_valid c) (by change 1712 + 576 ≤ 2920; decide)
    · rw [sums_slice]
      exact regionSlice_valid _ _ _ (frame_valid c) (by change 2288 + 576 ≤ 2920; decide)
    · exact c.outputValid
  · intro g h distinct writable p both
    have apart : ((layout c.cpu).region .scratch).Disjoint ((layout c.cpu).region .sums) := by
      rw [work_slice, sums_slice]
      exact regionSlices_disjoint _ _ _ _ _ (frame_valid c)
        (by decide) (by change 2288 + 576 ≤ 2920; decide)
    cases g <;> cases h
    · exact distinct rfl
    · exact absurd writable (by decide)
    · exact c.inputStack p ⟨both.1, work_inside c p both.2⟩
    · exact c.inputStack p ⟨both.1, sums_inside c p both.2⟩
    · exact c.inputOutput p both
    · exact absurd writable (by decide)
    · exact distinct rfl
    · exact c.otherStack p ⟨both.1, work_inside c p both.2⟩
    · exact c.otherStack p ⟨both.1, sums_inside c p both.2⟩
    · exact c.otherOutput p both
    · exact c.inputStack p ⟨both.2, work_inside c p both.1⟩
    · exact c.otherStack p ⟨both.2, work_inside c p both.1⟩
    · exact distinct rfl
    · exact apart p both
    · exact c.outputStack p ⟨both.2, work_inside c p both.1⟩
    · exact c.inputStack p ⟨both.2, sums_inside c p both.1⟩
    · exact c.otherStack p ⟨both.2, sums_inside c p both.1⟩
    · exact apart p both.symm
    · exact distinct rfl
    · exact c.outputStack p ⟨both.2, sums_inside c p both.1⟩
    · exact c.inputOutput p both.symm
    · exact c.otherOutput p both.symm
    · exact c.outputStack p ⟨both.1, work_inside c p both.2⟩
    · exact c.outputStack p ⟨both.1, sums_inside c p both.2⟩
    · exact distinct rfl
  · intro g p both
    cases g
    · exact c.inputStack p ⟨both.2, child_inside c p both.1⟩
    · exact c.otherStack p ⟨both.2, child_inside c p both.1⟩
    · rw [child_slice, work_slice] at both
      exact regionSlices_disjoint _ _ _ _ _ (frame_valid c)
        (by decide) (by change 1712 + 576 ≤ 2920; decide) p both
    · rw [child_slice, sums_slice] at both
      exact regionSlices_disjoint _ _ _ _ _ (frame_valid c)
        (by decide) (by change 2288 + 576 ≤ 2920; decide) p both
    · exact c.outputStack p ⟨both.2, child_inside c p both.1⟩

theorem output_exclusive {base : Val} (c : Invocation base) (d : Destination) (p : Val)
    (held : ((layout c.cpu).field d.group d.index).Contains p) : (scope c.cpu).exclusive p := by
  have whereAt := field_inside (valid_layout c) d.group d.index p held
  cases d with
  | result _ => exact .inl whereAt
  | scratch _ => exact .inr (work_inside c p whereAt)
  | sums _ => exact .inr (sums_inside c p whereAt)

theorem read_operand {base : Val} (c : Invocation base) (op : Operand) :
    Read ((layout c.cpu).field op.group op.index) c.authority := by
  intro p held
  have whereAt := field_inside (valid_layout c) op.group op.index p held
  cases op with
  | input _ => exact c.readInput p whereAt
  | other _ => exact c.readOther p whereAt
  | result _ => exact c.readOutput p whereAt
  | scratch _ => exact c.readStack p (work_inside c p whereAt)
  | sums _ => exact c.readStack p (sums_inside c p whereAt)

theorem write_destination {base : Val} (c : Invocation base) (d : Destination) :
    Write ((layout c.cpu).field d.group d.index) c.authority := by
  intro p held
  exact (output_exclusive c d p held).elim (c.writeOutput p) (c.writeStack p)

end Crypto.BlsFp12MulStandard.X86_64
