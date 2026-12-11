import Proofs.BlsG1Affine.X86Linked
import Proofs.BlsG1Affine.Canonical
import Proofs.BlsFp6Mul.X86Invocation

namespace Crypto.BlsG1Affine.X86_64

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint stackRegion_valid)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFpNeg (modulusWords)

def incoming (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩

def constants (s : Cpu) (p : Val) : Prop :=
  (Crypto.BlsFpInverse.X86_64.Standard.exponentArea (inverseBase s)).Contains p ∨
  (Crypto.BlsFpInverse.X86_64.Standard.oneArea accelerated (inverseBase s)).Contains p ∨
  (Crypto.BlsFpInverse.X86_64.Standard.poolArea accelerated (inverseBase s)).Contains p

def scope (s : Cpu) : BorrowScope where
  shared p := (∃ image : Image, (image.region s).Contains p) ∨ constants s p ∨
    (incoming s).Contains p ∨ (inputArea s).Contains p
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
  inputAligned : (layout cpu).inputBase.toNat % 8 = 0
  outputAligned : (layout cpu).outputBase.toNat % 8 = 0
  inputValid : (inputArea cpu).Valid
  outputValid : (outputArea cpu).Valid
  incomingValid : (incoming cpu).Valid
  poolValid : (Crypto.BlsFpInverse.X86_64.Standard.poolArea accelerated (inverseBase cpu)).Valid
  exponentValid : (Crypto.BlsFpInverse.X86_64.Standard.exponentArea (inverseBase cpu)).Valid
  oneValid : (Crypto.BlsFpInverse.X86_64.Standard.oneArea accelerated (inverseBase cpu)).Valid
  poolAligned : (Crypto.BlsFpInverse.X86_64.Standard.poolArea accelerated (inverseBase cpu)).base.toNat % 8 = 0
  exponentAligned : (Crypto.BlsFpInverse.X86_64.Standard.exponentArea (inverseBase cpu)).base.toNat % 8 = 0
  inputOutput : (inputArea cpu).Disjoint (outputArea cpu)
  inputStack : (inputArea cpu).Disjoint (frame cpu)
  outputStack : (outputArea cpu).Disjoint (frame cpu)
  separated : ∀ p, (scope cpu).exclusive p → ¬(scope cpu).shared p
  canonicalTarget : ∀ stage ∈ stages, canonical (callee stage.1 base) = true
  canonicalLink : ∀ stage ∈ stages, canonical (resume stage.2 base) = true
  returnCanonical : canonical (cpu.mem.readSize .q (incoming cpu).base) = true
  readInput : Read (inputArea cpu) authority
  readStack : Read (frame cpu) authority
  writeStack : Write (frame cpu) authority
  writeOutput : Write (outputArea cpu) authority
  readIncoming : Read (incoming cpu) authority
  readConstants : ∀ p, constants cpu p → canonical p = true ∧ authority.readable p
  exponentMatch : (readLimbs cpu.mem (Crypto.BlsFpInverse.X86_64.Standard.exponentArea (inverseBase cpu)).base).value =
    EthLib.Cryptography.Bls.Fp.modulus - 2
  oneMatch : (readLimbs cpu.mem (Crypto.BlsFpInverse.X86_64.Standard.oneArea accelerated (inverseBase cpu)).base).value =
    Crypto.BlsFpPow.montgomeryOne
  poolMatch : readLimbs cpu.mem (Crypto.BlsFpInverse.X86_64.Standard.poolArea accelerated (inverseBase cpu)).base = modulusWords
  inverseMatch : cpu.mem.readSize .q ((Crypto.BlsFpInverse.X86_64.Standard.poolArea accelerated (inverseBase cpu)).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  reduced : ∀ i : Fin 3, BlsG1Affine.reduced (read (layout cpu) cpu.mem (.input i))

theorem frame_valid {base : Val} (c : Invocation base) : (frame c.cpu).Valid :=
  stackRegion_valid _ _ c.stackAvailable

theorem work_slice (s : Cpu) : (layout s).region .temporary = regionSlice (frame s) 1008 144 := by
  have address : s.regs.get .rsp - 200#64 = s.regs.get .rsp - 1208#64 + 1008#64 := by bv_omega
  exact congrArg (fun p => Region.mk p 144) address

theorem child_slice (s : Cpu) : (layout s).child = regionSlice (frame s) 0 1008 := by
  change _ = (⟨(frame s).base + 0#64, 1008⟩ : Region)
  rw [BitVec.add_zero]
  rfl

theorem work_inside {base : Val} (c : Invocation base) (p : Val)
    (held : ((layout c.cpu).region .temporary).Contains p) : (frame c.cpu).Contains p := by
  rw [work_slice] at held
  exact regionSlice_inside _ _ _ (frame_valid c) (by change 1008 + 144 ≤ 1208; decide) p held

theorem child_inside {base : Val} (c : Invocation base) (p : Val)
    (held : (layout c.cpu).child.Contains p) : (frame c.cpu).Contains p := by
  rw [child_slice] at held
  exact regionSlice_inside _ _ _ (frame_valid c) (by change 1008 ≤ 1208; decide) p held

theorem valid_layout {base : Val} (c : Invocation base) : (layout c.cpu).Valid := by
  refine ⟨?_, ?_, ?_⟩
  · intro g
    cases g
    · exact c.inputValid
    · rw [work_slice]
      exact regionSlice_valid _ _ _ (frame_valid c) (by change 1008 + 144 ≤ 1208; decide)
    · exact c.outputValid
  · intro g h distinct p both
    cases g <;> cases h
    all_goals first
      | exact distinct rfl
      | exact c.inputOutput p both
      | exact c.inputOutput p both.symm
      | exact c.inputStack p ⟨both.1, work_inside c p both.2⟩
      | exact c.inputStack p ⟨both.2, work_inside c p both.1⟩
      | exact c.outputStack p ⟨both.1, work_inside c p both.2⟩
      | exact c.outputStack p ⟨both.2, work_inside c p both.1⟩
  · intro g p both
    cases g
    · exact c.inputStack p ⟨both.2, child_inside c p both.1⟩
    · rw [child_slice, work_slice] at both
      exact regionSlices_disjoint _ _ _ _ _ (frame_valid c)
        (by decide) (by change 1008 + 144 ≤ 1208; decide) p both
    · exact c.outputStack p ⟨both.2, child_inside c p both.1⟩

theorem output_exclusive {base : Val} (c : Invocation base) (op : Operand)
    (writable : op.buffer ≠ .input) (p : Val)
    (held : (op.area (layout c.cpu)).Contains p) : (scope c.cpu).exclusive p := by
  have whereAt := Operand.inside (valid_layout c) held
  cases which : op.buffer
  · exact (writable which).elim
  · exact .inr (work_inside c p (which ▸ whereAt))
  · exact .inl (by simpa only [outputArea, which] using whereAt)

theorem read_operand {base : Val} (c : Invocation base) (op : Operand)
    (usable : op.buffer ≠ .output) : Read (op.area (layout c.cpu)) c.authority := by
  intro p held
  have whereAt := op.inside (valid_layout c) held
  cases which : op.buffer
  · exact c.readInput p (by simpa only [inputArea, which] using whereAt)
  · exact c.readStack p (work_inside c p (which ▸ whereAt))
  · exact (usable which).elim

theorem write_operand {base : Val} (c : Invocation base) (op : Operand)
    (writable : op.buffer ≠ .input) : Write (op.area (layout c.cpu)) c.authority := by
  intro p held
  rcases output_exclusive c op writable p held with out | scratch
  · exact c.writeOutput p out
  · exact c.writeStack p scratch

end Crypto.BlsG1Affine.X86_64
