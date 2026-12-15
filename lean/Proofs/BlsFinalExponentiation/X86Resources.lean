import Proofs.BlsFinalExponentiation.X86Pair

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2500000

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFpNeg (modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Neg (readFp2)

namespace Crypto.BlsFp12Inverse.X86_64

variable [FeatureProfile]

structure FinalTables (cpu : Cpu) (m : Mem) : Prop where
  addValid : (Crypto.BlsFp2Inverse.X86_64.addPool hasADX (BlsFp6Inverse.X86_64.inverseBase (nested cpu))).Valid
  negValid : (Crypto.BlsFp2Inverse.X86_64.negPool hasADX (BlsFp6Inverse.X86_64.inverseBase (nested cpu))).Valid
  poolValid : (Crypto.BlsFp2Inverse.X86_64.pool hasADX (BlsFp6Inverse.X86_64.inverseBase (nested cpu))).Valid
  exponentValid : (Crypto.BlsFp2Inverse.X86_64.exponentArea hasADX (BlsFp6Inverse.X86_64.inverseBase (nested cpu))).Valid
  oneValid : (Crypto.BlsFp2Inverse.X86_64.oneArea hasADX (BlsFp6Inverse.X86_64.inverseBase (nested cpu))).Valid
  poolAligned : (Crypto.BlsFp2Inverse.X86_64.pool hasADX (BlsFp6Inverse.X86_64.inverseBase (nested cpu))).base.toNat % 8 = 0
  exponentAligned : (Crypto.BlsFp2Inverse.X86_64.exponentArea hasADX (BlsFp6Inverse.X86_64.inverseBase (nested cpu))).base.toNat % 8 = 0
  arithmeticValid : ∀ inv op, (arithmeticPool cpu inv op).Valid
  arithmeticMatch : ∀ inv op, readLimbs m (arithmeticPool cpu inv op).base = modulusWords
  arithmeticInverse : ∀ inv, m.readSize .q ((arithmeticPool cpu inv .multiply).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  localExtent : ∀ op, (localPool cpu op).Valid
  localAligned : ∀ op, (localPool cpu op).base.toNat % 8 = 0
  localMatch : ∀ op, readLimbs m (localPool cpu op).base = modulusWords
  canonicalTarget : ∀ stage ∈ stages, canonical (callee stage.1 cpu.rip) = true
  canonicalLink : ∀ stage ∈ stages, canonical (resume stage.2 cpu.rip) = true
  exponentMatch : (readLimbs m (Crypto.BlsFp2Inverse.X86_64.exponentArea hasADX (BlsFp6Inverse.X86_64.inverseBase (nested cpu))).base).value =
    EthLib.Cryptography.Bls.Fp.modulus - 2
  oneMatch : (readLimbs m (Crypto.BlsFp2Inverse.X86_64.oneArea hasADX (BlsFp6Inverse.X86_64.inverseBase (nested cpu))).base).value =
    Crypto.BlsFpPow.montgomeryOne
  addMatch : readLimbs m (Crypto.BlsFp2Inverse.X86_64.addPool hasADX (BlsFp6Inverse.X86_64.inverseBase (nested cpu))).base = modulusWords
  negMatch : readLimbs m (Crypto.BlsFp2Inverse.X86_64.negPool hasADX (BlsFp6Inverse.X86_64.inverseBase (nested cpu))).base = modulusWords
  poolMatch : readLimbs m (Crypto.BlsFp2Inverse.X86_64.pool hasADX (BlsFp6Inverse.X86_64.inverseBase (nested cpu))).base = modulusWords
  inverseMatch : m.readSize .q ((Crypto.BlsFp2Inverse.X86_64.pool hasADX (BlsFp6Inverse.X86_64.inverseBase (nested cpu))).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

end Crypto.BlsFp12Inverse.X86_64

namespace Crypto.BlsFp12MulStandard.X86_64

variable [FeatureProfile]

structure FinalTables (cpu : Cpu) (m : Mem) : Prop where
  arithmeticValid : ∀ op, (arithmeticPool cpu op).Valid
  arithmeticMatch : ∀ op, readLimbs m (arithmeticPool cpu op).base = modulusWords
  arithmeticInverse : m.readSize .q ((arithmeticPool cpu .multiply).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  localExtent : ∀ op, (localPool cpu op).Valid
  localAligned : ∀ op, (localPool cpu op).base.toNat % 8 = 0
  localMatch : ∀ op, readLimbs m (localPool cpu op).base = modulusWords
  canonicalTarget : ∀ stage ∈ stages, canonical (callee stage.1 cpu.rip) = true
  canonicalLink : ∀ stage ∈ stages, canonical (resume stage.2 cpu.rip) = true

end Crypto.BlsFp12MulStandard.X86_64

namespace Crypto.BlsFp12Frobenius.X86_64

variable [FeatureProfile]

structure FinalTables (cpu : Cpu) (m : Mem) : Prop where
  tableValid : ∀ t : Table, (t.region cpu.rip).Valid
  powersValue : ∀ i : Fin 6, readFp2 (byteView m) (laneAddr (powers cpu.rip) i) = table i
  offsets : ∀ i : Fin 6, IndexContents cpu.rip {cpu with mem := m} i
  negModulus : readWords (byteView m) (Table.region cpu.rip .negPool).base = modulusWords
  modulus : ∀ op, readWords (byteView m) (Table.region cpu.rip (.pool op)).base = modulusWords
  inverse : m.readSize .q ((Table.region cpu.rip (.pool .multiply)).base + 48#64) = BitVec.ofNat 64 BlsFpMul.negInverse
  powersAligned : (powers cpu.rip).toNat % 8 = 0
  negReturn : canonical (cpu.rip + 159#64) = true
  mulReturn : canonical (cpu.rip + 179#64) = true

end Crypto.BlsFp12Frobenius.X86_64

namespace Crypto.BlsFp12CyclotomicPow.X86_64

variable [FeatureProfile]

structure FinalTables (cpu : Cpu) (m : Mem) : Prop where
  constantsValid : ∀ i, (constantRegion cpu i).Valid
  squareTargets : ∀ stage ∈ BlsFp12CyclotomicSquareStandard.X86_64.stages,
    canonical (BlsFp12CyclotomicSquareStandard.X86_64.callee stage.1 (squareAnchor cpu).rip) = true
  squareLinks : ∀ stage ∈ BlsFp12CyclotomicSquareStandard.X86_64.stages,
    canonical (BlsFp12CyclotomicSquareStandard.X86_64.resume stage.2 (squareAnchor cpu).rip) = true
  multiplyTargets : ∀ stage ∈ BlsFp12MulStandard.X86_64.stages,
    canonical (BlsFp12MulStandard.X86_64.callee stage.1 (multiplyAnchor cpu).rip) = true
  multiplyLinks : ∀ stage ∈ BlsFp12MulStandard.X86_64.stages,
    canonical (BlsFp12MulStandard.X86_64.resume stage.2 (multiplyAnchor cpu).rip) = true
  identity : (BlsFpNeg.ARM64.readWords (byteView m) (constantRegion cpu .one).base).value =
    2 ^ 384 % BlsFpNeg.modulus
  modulus : ∀ square : Bool, ∀ op, BlsFpMul.X86_64.readLimbs m
    (constantRegion cpu (if square then .squarePool op else .multiplyPool op)).base = BlsFpNeg.modulusWords
  localMatch : ∀ op, BlsFpMul.X86_64.readLimbs m (constantRegion cpu (.localPool op)).base = BlsFpNeg.modulusWords
  localAligned : ∀ op, (constantRegion cpu (.localPool op)).base.toNat % 8 = 0
  inverse : ∀ square : Bool,
    m.readSize .q ((constantRegion cpu (if square then .squarePool .multiply else .multiplyPool .multiply)).base + 48#64) =
      BitVec.ofNat 64 BlsFpMul.negInverse

end Crypto.BlsFp12CyclotomicPow.X86_64


namespace Crypto.BlsFinalExponentiation.X86_64

open Crypto.BlsFp12Mul (whole)
open Crypto.BlsFp6Mul.X86_64 (Read Write)
open Crypto.HMACSHA256 (stackRegion)

variable [FeatureProfile]

def tableBase (start : Cpu) := start.rip + BitVec.ofInt 64 x86ExponentDelta

inductive Constant (start : Cpu) (p : Val) : Prop where
  | exponent (hit : (Region.mk (tableBase start) 24).Contains p)
  | inverse {s : Cpu} (pc : s.rip = (inverseAnchor start).rip) (hit : BlsFp12Inverse.X86_64.constants s p)
  | multiply {s : Cpu} (pc : s.rip = (multiplyAnchor start).rip) (hit : BlsFp12MulStandard.X86_64.constants s p)
  | conjugate {s : Cpu} (pc : s.rip = (conjugateAnchor start).rip) (hit : (BlsFp12Conjugate.X86_64.constants s).Contains p)
  | frobenius {s : Cpu} (pc : s.rip = (frobeniusAnchor start).rip) (i : BlsFp12Frobenius.X86_64.Table)
      (hit : (i.region s.rip).Contains p)
  | power {s : Cpu} (pc : s.rip = (powerAnchor start).rip) (i : BlsFp12CyclotomicPow.X86_64.Constant)
      (hit : (BlsFp12CyclotomicPow.X86_64.constantRegion s i).Contains p)

structure ConjugateTables (s : Cpu) (m : Mem) : Prop where
  poolAligned : (BlsFp12Conjugate.X86_64.constants s).base.toNat % 8 = 0
  callTarget : canonical (BlsFp12Conjugate.X86_64.calleeAddr s.rip) = true
  childTargets : ∀ site : BlsFp6NegStandard.X86_64.CallSite,
    canonical (site.target (BlsFp12Conjugate.X86_64.childStart s)) = true
  childLinks : ∀ site : BlsFp6NegStandard.X86_64.CallSite,
    canonical (site.link (BlsFp12Conjugate.X86_64.childStart s)) = true
  resumeCanonical : canonical (BlsFp12Conjugate.X86_64.resume s.rip) = true
  constantsValid : (BlsFp12Conjugate.X86_64.constants s).Valid
  modulus : readWords (byteView m) (BlsFp12Conjugate.X86_64.constants s).base = modulusWords

structure Tables (start : Cpu) (m : Mem) : Prop where
  valid : (Region.mk (tableBase start) 24).Valid
  aligned : (tableBase start).toNat % 8 = 0
  exponents : ∀ e : Exponent, m.readSize .q (tableBase start + BitVec.ofNat 64 e.offset) = BitVec.ofNat 64 e.value
  inv : ∀ s : Cpu, s.rip = (inverseAnchor start).rip → BlsFp12Inverse.X86_64.FinalTables s m
  mul : ∀ s : Cpu, s.rip = (multiplyAnchor start).rip → BlsFp12MulStandard.X86_64.FinalTables s m
  conj : ∀ s : Cpu, s.rip = (conjugateAnchor start).rip → ConjugateTables s m
  frob : ∀ s : Cpu, s.rip = (frobeniusAnchor start).rip → BlsFp12Frobenius.X86_64.FinalTables s m
  pow : ∀ s : Cpu, s.rip = (powerAnchor start).rip → BlsFp12CyclotomicPow.X86_64.FinalTables s m

structure Resources (start : Cpu) (a : Authority) (l : Layout) (s : Cpu) : Prop where
  placed : Placed start s a
  code : ∀ i, (text start i).Valid
  valid : l.Valid
  table : l.table = tableBase start
  aligned : ∀ i : Slot, (i.address l).toNat % 8 = 0
  data : Tables start s.mem
  tables : ∀ p, Constant start p → canonical p = true ∧ a.readable p
  inputs : ∀ i : Slot, Read (i.region l) a
  area : Read l.child a
  write : ∀ p, (l.child.Contains p ∨ ∃ i : Slot, i ≠ .input ∧ (i.region l).Contains p) →
    (canonical p = true ∧ a.writable p) ∧ ¬Constant start p ∧ ∀ i, ¬(text start i).Contains p
  wx : ∀ p, a.executable p → ¬a.writable p

structure Launch (start : Cpu) (a : Authority) (l : Layout) (st : Stage) (s : Cpu) : Prop
    extends AtCall start l st s where
  storage : Resources start a l s
  inputs : st.site.Inputs l (byteView s.mem)
  alignedSP : (s.regs.get .rsp).toNat % 16 = 8
  available : 3560 ≤ (s.regs.get .rsp).toNat
  returnCanonical : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true

end Crypto.BlsFinalExponentiation.X86_64
