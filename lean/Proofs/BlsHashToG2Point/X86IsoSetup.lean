import Proofs.BlsHashToG2Point.IsoData
import Proofs.BlsIsoMapG2.X86Ambient

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.X86_64.IsoCall

open Crypto.BlsIsoMapG2.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView Environment ReportedAccess platformState savedReg)
open Crypto.X86_64.FieldReplay (loaded ScheduledExecution)
open Crypto.X86_64.Linked (Family LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFpNeg (modulusWords)
open Crypto.BlsFp6Mul.X86_64 (Subset permits_weaken field_weaken)
open Crypto.Keccak256 (byteLength)

open Crypto.BlsIsoMapG2.X86_64.Ambient (Call)
open Crypto.X86_64 (byteView_read64)
open Crypto.BlsFpNeg.ARM64 (readWords)
variable [FeatureProfile]

omit [FeatureProfile] in
theorem limbs (m : Mem) (p : Val) : readLimbs m p = readWords (byteView m) p := by
  simp only [readLimbs,readWords,byteView_read64]
  rfl

omit [FeatureProfile] in
theorem pair_read (r : BlsIsoMapG2.Layout) (m : Mem) (op : BlsIsoMapG2.Operand) :
    BlsIsoMapG2.X86_64.read r m op = BlsIsoMapG2.read r (byteView m) op := by
  simp only [BlsIsoMapG2.X86_64.read,limbs]
  rfl

structure Setup (l : Layout) (k : Fin 2) (base : Address) (auth : Authority) (s : Cpu) : Prop where
  room : Room l (s.regs.get .rsp) 1704
  src : s.regs.get .rdi = l.addr (.xy k)
  dst : s.regs.get .rsi = l.addr (.q k)
  data : Reduced (byteView s.mem) (l.addr (.xy k))
  curve : Table (inputValue s)
  curveValid : (inputArea s true).Valid
  curveAligned : ((layout s).inputBase true).toNat % 8 = 0
  curveWork : (inputArea s true).Disjoint l.work
  curveStack : (inputArea s true).Disjoint (frame s)

  workRead : Read l.work auth
  workWrite : Write l.work auth
  curveRead : Read (inputArea s true) auth
  linkWork : (incoming s).Disjoint l.work
  linkStack : (incoming s).Disjoint (frame s)
  noCode : ∀ p, l.work.Contains p ∨ (frame s).Contains p → ¬ (∃ i : BlsIsoMapG2.X86_64.Image, (i.region s).Contains p)
  noLiteral : ∀ p, l.work.Contains p ∨ (frame s).Contains p → ¬ constants s p
  pc : s.rip = base
  live : s.ms = none
  codeLoaded : ∀ i : BlsIsoMapG2.X86_64.Image, loaded i.bytes (i.address s) s
  executeCode : ∀ i : BlsIsoMapG2.X86_64.Image, ∀ j < byteLength i.bytes,
    canonical (i.address s + BitVec.ofNat 64 j) = true ∧ auth.executable (i.address s + BitVec.ofNat 64 j)
  codeValid : ∀ i : BlsIsoMapG2.X86_64.Image, (i.region s).Valid
  stackAligned : (s.regs.get .rsp).toNat % 16 = 8
  incomingValid : (incoming s).Valid
  addValid : (Crypto.BlsFp2Inverse.X86_64.addPool hasADX (inverseBase s)).Valid
  negValid : (Crypto.BlsFp2Inverse.X86_64.negPool hasADX (inverseBase s)).Valid
  poolValid : (Crypto.BlsFp2Inverse.X86_64.pool hasADX (inverseBase s)).Valid
  exponentValid : (Crypto.BlsFp2Inverse.X86_64.exponentArea hasADX (inverseBase s)).Valid
  oneValid : (Crypto.BlsFp2Inverse.X86_64.oneArea hasADX (inverseBase s)).Valid
  poolAligned : (Crypto.BlsFp2Inverse.X86_64.pool hasADX (inverseBase s)).base.toNat % 8 = 0
  exponentAligned : (Crypto.BlsFp2Inverse.X86_64.exponentArea hasADX (inverseBase s)).base.toNat % 8 = 0
  arithmeticValid : ∀ op, (arithmeticPool s op).Valid
  arithmeticMatch : ∀ op, readLimbs s.mem (arithmeticPool s op).base = modulusWords
  arithmeticInverse : s.mem.readSize .q ((arithmeticPool s .multiply).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  canonicalTarget : ∀ stage ∈ stages, canonical (callee stage.1 base) = true
  canonicalLink : ∀ stage ∈ stages, canonical (resume stage.2 base) = true
  returnCanonical : canonical (s.mem.readSize .q (incoming s).base) = true
  readStack : Read (frame s) auth
  writeStack : Write (frame s) auth
  readIncoming : Read (incoming s) auth
  readConstants : ∀ p, constants s p → canonical p = true ∧ auth.readable p
  exponentMatch : (readLimbs s.mem (Crypto.BlsFp2Inverse.X86_64.exponentArea hasADX (inverseBase s)).base).value =
    EthLib.Cryptography.Bls.Fp.modulus - 2
  oneMatch : (readLimbs s.mem (Crypto.BlsFp2Inverse.X86_64.oneArea hasADX (inverseBase s)).base).value =
    Crypto.BlsFpPow.montgomeryOne
  addMatch : readLimbs s.mem (Crypto.BlsFp2Inverse.X86_64.addPool hasADX (inverseBase s)).base = modulusWords
  negMatch : readLimbs s.mem (Crypto.BlsFp2Inverse.X86_64.negPool hasADX (inverseBase s)).base = modulusWords
  poolMatch : readLimbs s.mem (Crypto.BlsFp2Inverse.X86_64.pool hasADX (inverseBase s)).base = modulusWords
  inverseMatch : s.mem.readSize .q ((Crypto.BlsFp2Inverse.X86_64.pool hasADX (inverseBase s)).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

variable {l : Layout} {k : Fin 2} {base : Address} {auth : Authority} {s : Cpu}
namespace Setup
variable (h : Setup l k base auth s)
include h

theorem input_base : (layout s).inputBase false = l.addr (.xy k) := h.src
theorem output_base : (layout s).resultBase = l.addr (.q k) := h.dst

theorem input_eq : inputArea s false = l.area (.xy k) := by
  change (⟨s.regs.get .rdi,192⟩ : Region) = _
  rw [h.src]
  rfl

theorem output_eq : outputArea s = l.area (.q k) := by
  change (⟨s.regs.get .rsi,288⟩ : Region) = _
  rw [h.dst]
  rfl

theorem exclusive (p : Address) (e : (scope s).exclusive p) :
    l.work.Contains p ∨ (frame s).Contains p := by
  rcases e with out | stack
  · rw [h.output_eq] at out
    exact .inl (h.room.valid.inside _ _ out)
  · exact .inr stack

theorem canonical : BlsIsoMapG2.canonicalInputs (inputValue s) := by

  have convert : inputValue s =
      (fun i => BlsIsoMapG2.read (layout s) (byteView s.mem) (.input i)) :=
    funext (fun i => pair_read (layout s) s.mem (.input i))
  rw [convert]
  exact iso_parameters h.input_base h.data (convert ▸ h.curve : Table
    (fun i => BlsIsoMapG2.read (layout s) (byteView s.mem) (.input i)))

theorem separation (p : Address) (e : (scope s).exclusive p) : ¬(scope s).shared p := by
  intro sh
  have w := h.exclusive p e
  rcases sh with im | lit | link | ⟨b,hit⟩
  · exact h.noCode p w im
  · exact h.noLiteral p w lit
  · exact w.elim (fun a => h.linkWork p ⟨link,a⟩) (fun a => h.linkStack p ⟨link,a⟩)
  · cases b
    · rw [h.input_eq] at hit
      rcases e with out | stk
      · rw [h.output_eq] at out
        exact h.room.valid.iso_input k k p ⟨out,hit⟩
      · exact h.room.area _ p ⟨stk,hit⟩
    · exact w.elim (fun a => h.curveWork p ⟨hit,a⟩) (fun a => h.curveStack p ⟨hit,a⟩)

end Setup

noncomputable def invoke (h : Setup l k base auth s) : Call base where
  cpu := s
  authority := auth
  pc := h.pc
  live := h.live
  codeLoaded := h.codeLoaded
  executeCode := h.executeCode
  codeValid := h.codeValid
  stackAvailable := h.room.available
  stackAligned := h.stackAligned
  inputAligned := by
    rintro (_|_)
    · rw [h.input_base]; exact h.room.valid.aligned _
    · exact h.curveAligned
  outputAligned := by rw [h.output_base]; exact h.room.valid.aligned _
  inputValid := by
    rintro (_|_)
    · rw [h.input_eq]; exact h.room.valid.area _
    · exact h.curveValid
  outputValid := by rw [h.output_eq]; exact h.room.valid.area _
  incomingValid := h.incomingValid
  addValid := h.addValid
  negValid := h.negValid
  poolValid := h.poolValid
  exponentValid := h.exponentValid
  oneValid := h.oneValid
  poolAligned := h.poolAligned
  exponentAligned := h.exponentAligned
  arithmeticValid := h.arithmeticValid
  arithmeticMatch := h.arithmeticMatch
  arithmeticInverse := h.arithmeticInverse
  inputOutput := by
    rintro (_|_) <;> rw [h.output_eq]
    · rw [h.input_eq]; exact fun p hit => h.room.valid.iso_input k k p ⟨hit.2,hit.1⟩
    · exact fun p hit => h.curveWork p ⟨hit.1,h.room.valid.inside _ _ hit.2⟩
  inputStack := by
    rintro (_|_)
    · rw [h.input_eq]; exact fun p hit => h.room.area _ p ⟨hit.2,hit.1⟩
    · exact h.curveStack
  outputStack := by rw [h.output_eq]; exact fun p hit => h.room.area _ p ⟨hit.2,hit.1⟩
  separated := h.separation
  canonicalTarget := h.canonicalTarget
  canonicalLink := h.canonicalLink
  returnCanonical := h.returnCanonical
  readInput := by
    rintro (_|_)
    · rw [h.input_eq]; exact fun p hit => h.workRead p (h.room.valid.inside _ _ hit)
    · exact h.curveRead
  readStack := h.readStack
  writeStack := h.writeStack
  readOutput := by rw [h.output_eq]; exact fun p hit => h.workRead p (h.room.valid.inside _ _ hit)
  writeOutput := by rw [h.output_eq]; exact fun p hit => h.workWrite p (h.room.valid.inside _ _ hit)
  readIncoming := h.readIncoming
  readConstants := h.readConstants
  exponentMatch := h.exponentMatch
  oneMatch := h.oneMatch
  addMatch := h.addMatch
  negMatch := h.negMatch
  poolMatch := h.poolMatch
  inverseMatch := h.inverseMatch
  parameters := h.canonical

#print axioms limbs
#print axioms pair_read
#print axioms Setup.input_base
#print axioms Setup.output_base
#print axioms Setup.input_eq
#print axioms Setup.output_eq
#print axioms Setup.exclusive
#print axioms Setup.canonical
#print axioms Setup.separation

end Crypto.BlsHashToG2Point.X86_64.IsoCall
