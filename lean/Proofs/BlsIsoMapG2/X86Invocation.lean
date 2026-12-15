import Proofs.BlsFp2MulStandard.X86Invocation
import Proofs.BlsIsoMapG2.X86Linked
import Proofs.BlsIsoMapG2.Coefficient
import Proofs.BlsFp6Mul.X86Invocation

namespace Crypto.BlsIsoMapG2.X86_64

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint stackRegion_valid)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFpNeg (modulusWords)

def incoming (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩

def arithmeticPool (s : Cpu) :=
  Crypto.BlsFp2MulStandard.X86_64.poolRegion hasADX (anchor s (if hasADX then x86ShaMulDelta else x86MulDelta))

def constants (s : Cpu) (p : Val) : Prop :=
  Crypto.BlsFp2Inverse.X86_64.constants hasADX (inverseBase s) p ∨ ∃ op, (arithmeticPool s op).Contains p

def scope (s : Cpu) : BorrowScope where
  shared p := (∃ image : Image, (image.region s).Contains p) ∨ constants s p ∨
    (incoming s).Contains p ∨ ∃ b, (inputArea s b).Contains p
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
  inputAligned : ∀ b, ((layout cpu).inputBase b).toNat % 8 = 0
  outputAligned : (layout cpu).resultBase.toNat % 8 = 0
  inputValid : ∀ b, (inputArea cpu b).Valid
  outputValid : (outputArea cpu).Valid
  incomingValid : (incoming cpu).Valid
  addValid : (Crypto.BlsFp2Inverse.X86_64.addPool hasADX (inverseBase cpu)).Valid
  negValid : (Crypto.BlsFp2Inverse.X86_64.negPool hasADX (inverseBase cpu)).Valid
  poolValid : (Crypto.BlsFp2Inverse.X86_64.pool hasADX (inverseBase cpu)).Valid
  exponentValid : (Crypto.BlsFp2Inverse.X86_64.exponentArea hasADX (inverseBase cpu)).Valid
  oneValid : (Crypto.BlsFp2Inverse.X86_64.oneArea hasADX (inverseBase cpu)).Valid
  poolAligned : (Crypto.BlsFp2Inverse.X86_64.pool hasADX (inverseBase cpu)).base.toNat % 8 = 0
  exponentAligned : (Crypto.BlsFp2Inverse.X86_64.exponentArea hasADX (inverseBase cpu)).base.toNat % 8 = 0
  arithmeticValid : ∀ op, (arithmeticPool cpu op).Valid
  arithmeticMatch : ∀ op, readLimbs cpu.mem (arithmeticPool cpu op).base = modulusWords
  arithmeticInverse : cpu.mem.readSize .q ((arithmeticPool cpu .multiply).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  inputOutput : ∀ b, (inputArea cpu b).Disjoint (outputArea cpu)
  inputStack : ∀ b, (inputArea cpu b).Disjoint (frame cpu)
  outputStack : (outputArea cpu).Disjoint (frame cpu)
  separated : ∀ p, (scope cpu).exclusive p → ¬(scope cpu).shared p
  canonicalTarget : ∀ stage ∈ stages, canonical (callee stage.1 base) = true
  canonicalLink : ∀ stage ∈ stages, canonical (resume stage.2 base) = true
  returnCanonical : canonical (cpu.mem.readSize .q (incoming cpu).base) = true
  readInput : ∀ b, Read (inputArea cpu b) authority
  readStack : Read (frame cpu) authority
  writeStack : Write (frame cpu) authority
  readOutput : Read (outputArea cpu) authority
  writeOutput : Write (outputArea cpu) authority
  readIncoming : Read (incoming cpu) authority
  readConstants : ∀ p, constants cpu p → canonical p = true ∧ authority.readable p
  exponentMatch : (readLimbs cpu.mem (Crypto.BlsFp2Inverse.X86_64.exponentArea hasADX (inverseBase cpu)).base).value =
    EthLib.Cryptography.Bls.Fp.modulus - 2
  oneMatch : (readLimbs cpu.mem (Crypto.BlsFp2Inverse.X86_64.oneArea hasADX (inverseBase cpu)).base).value =
    Crypto.BlsFpPow.montgomeryOne
  addMatch : readLimbs cpu.mem (Crypto.BlsFp2Inverse.X86_64.addPool hasADX (inverseBase cpu)).base = modulusWords
  negMatch : readLimbs cpu.mem (Crypto.BlsFp2Inverse.X86_64.negPool hasADX (inverseBase cpu)).base = modulusWords
  poolMatch : readLimbs cpu.mem (Crypto.BlsFp2Inverse.X86_64.pool hasADX (inverseBase cpu)).base = modulusWords
  inverseMatch : cpu.mem.readSize .q ((Crypto.BlsFp2Inverse.X86_64.pool hasADX (inverseBase cpu)).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  parameters : canonicalInputs (fun i => read (layout cpu) cpu.mem (.input i))

theorem frame_valid {base : Val} (c : Invocation base) : (frame c.cpu).Valid :=
  stackRegion_valid _ _ c.stackAvailable

theorem work_slice (s : Cpu) : (layout s).group .work = regionSlice (frame s) 1168 480 := by
  have address : s.regs.get .rsp - 536#64 = s.regs.get .rsp - 1704#64 + 1168#64 := by bv_omega
  exact congrArg (fun p => Region.mk p 480) address

theorem child_slice (s : Cpu) : (layout s).child = regionSlice (frame s) 0 1168 := by
  change _ = (⟨(frame s).base + 0#64, 1168⟩ : Region)
  rw [BitVec.add_zero]
  rfl

theorem work_inside {base : Val} (c : Invocation base) (p : Val)
    (held : ((layout c.cpu).group .work).Contains p) : (frame c.cpu).Contains p := by
  rw [work_slice] at held
  exact regionSlice_inside _ _ _ (frame_valid c) (by change 1168 + 480 ≤ 1704; decide) p held

theorem child_inside {base : Val} (c : Invocation base) (p : Val)
    (held : (layout c.cpu).child.Contains p) : (frame c.cpu).Contains p := by
  rw [child_slice] at held
  exact regionSlice_inside _ _ _ (frame_valid c) (by change 1168 ≤ 1704; decide) p held

theorem valid_layout {base : Val} (c : Invocation base) : (layout c.cpu).Valid := by
  refine ⟨?_, ?_, ?_⟩
  · intro g
    cases g
    · exact c.inputValid _
    · rw [work_slice]
      exact regionSlice_valid _ _ _ (frame_valid c) (by change 1168 + 480 ≤ 1704; decide)
    · exact c.outputValid
  · intro g h write distinct p both
    cases g <;> cases h
    all_goals first
      | exact write _ rfl
      | exact distinct rfl
      | exact c.inputOutput _ p both
      | exact c.inputOutput _ p both.symm
      | exact c.inputStack _ p ⟨both.1, work_inside c p both.2⟩
      | exact c.inputStack _ p ⟨both.2, work_inside c p both.1⟩
      | exact c.outputStack p ⟨both.1, work_inside c p both.2⟩
      | exact c.outputStack p ⟨both.2, work_inside c p both.1⟩
  · intro g p both
    cases g
    · exact c.inputStack _ p ⟨both.2, child_inside c p both.1⟩
    · rw [child_slice, work_slice] at both
      exact regionSlices_disjoint _ _ _ _ _ (frame_valid c)
        (by decide) (by change 1168 + 480 ≤ 1704; decide) p both
    · exact c.outputStack p ⟨both.2, child_inside c p both.1⟩

theorem output_exclusive {base : Val} (c : Invocation base) (i : Fin 8) (p : Val)
    (held : ((Operand.work i).region (layout c.cpu)).Contains p) : (scope c.cpu).exclusive p := by
  have whereAt := Operand.inside (valid_layout c) (.work i) held
  cases which : (Operand.work i).group
  · exact False.elim (Operand.work_writable _ _ which)
  · exact .inr (work_inside c p (which ▸ whereAt))
  · exact .inl (by simpa only [outputArea, which] using whereAt)

theorem read_operand {base : Val} (c : Invocation base) (op : Operand)
    : Read (op.region (layout c.cpu)) c.authority := by
  intro p held
  have whereAt := op.inside (valid_layout c) held
  cases which : op.group
  · exact c.readInput _ p (by simpa only [inputArea, which] using whereAt)
  · exact c.readStack p (work_inside c p (which ▸ whereAt))
  · exact c.readOutput p (by simpa only [outputArea, which] using whereAt)

theorem write_operand {base : Val} (c : Invocation base) (i : Fin 8) :
    Write ((Operand.work i).region (layout c.cpu)) c.authority := by
  intro p held
  rcases output_exclusive c i p held with out | scratch
  · exact c.writeOutput p out
  · exact c.writeStack p scratch

end Crypto.BlsIsoMapG2.X86_64
