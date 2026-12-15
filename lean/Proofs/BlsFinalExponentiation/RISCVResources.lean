import Proofs.BlsFinalExponentiation.RISCVPair

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2500000

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort (RAMWindow ChunkCodePlacement)
open Crypto.BlsFpPow.RISCV64.Standard (Window)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpNeg (modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.BlsFp12Frobenius.RISCV64 (Read Write)
open Crypto.Keccak256 (byteLength)
open Crypto.P256.ModAdd.RISCV64.Linked (Loaded)

namespace Crypto.BlsFp12Inverse.RISCV64

structure FinalTables (cpu : CPU) (m : Crypto.RISCV64.Memory) : Prop where
  exponent : Window (Crypto.BlsFp2Inverse.RISCV64.exponentArea (BlsFp6Inverse.RISCV64.inverseBase (nested cpu)))
  pool : Window (Crypto.BlsFp2Inverse.RISCV64.poolArea (BlsFp6Inverse.RISCV64.inverseBase (nested cpu)))
  addPool : Window (Crypto.BlsFp2Inverse.RISCV64.addArea (BlsFp6Inverse.RISCV64.inverseBase (nested cpu)))
  negPool : Window (Crypto.BlsFp2Inverse.RISCV64.negArea (BlsFp6Inverse.RISCV64.inverseBase (nested cpu)))
  one : Window (Crypto.BlsFp2Inverse.RISCV64.oneArea (BlsFp6Inverse.RISCV64.inverseBase (nested cpu)))
  arithmetic : ∀ inv op, Window (arithmeticPool cpu inv op)
  arithmeticMatch : ∀ inv op, readLimbs m (arithmeticPool cpu inv op).base = modulusWords
  arithmeticInverse : ∀ inv, m.read64 ((arithmeticPool cpu inv .multiply).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  localWindow : ∀ op, Window (localPool cpu op)
  localMatch : ∀ op, readLimbs m (localPool cpu op).base = modulusWords
  exponentMatch : (readLimbs m (Crypto.BlsFp2Inverse.RISCV64.exponentArea (BlsFp6Inverse.RISCV64.inverseBase (nested cpu))).base).value =
    EthLib.Cryptography.Bls.Fp.modulus - 2
  oneMatch : (readLimbs m (Crypto.BlsFp2Inverse.RISCV64.oneArea (BlsFp6Inverse.RISCV64.inverseBase (nested cpu))).base).value =
    Crypto.BlsFpPow.montgomeryOne
  addMatch : readLimbs m (Crypto.BlsFp2Inverse.RISCV64.addArea (BlsFp6Inverse.RISCV64.inverseBase (nested cpu))).base = modulusWords
  negMatch : readLimbs m (Crypto.BlsFp2Inverse.RISCV64.negArea (BlsFp6Inverse.RISCV64.inverseBase (nested cpu))).base = modulusWords
  poolMatch : readLimbs m (Crypto.BlsFp2Inverse.RISCV64.poolArea (BlsFp6Inverse.RISCV64.inverseBase (nested cpu))).base = modulusWords
  inverseMatch : m.read64 ((Crypto.BlsFp2Inverse.RISCV64.poolArea (BlsFp6Inverse.RISCV64.inverseBase (nested cpu))).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

end Crypto.BlsFp12Inverse.RISCV64

namespace Crypto.BlsFp12MulStandard.RISCV64

structure FinalTables (cpu : CPU) (m : Crypto.RISCV64.Memory) : Prop where
  arithmetic : ∀ op, Window (arithmeticPool cpu op)
  arithmeticMatch : ∀ op, readLimbs m (arithmeticPool cpu op).base = modulusWords
  arithmeticInverse : m.read64 ((arithmeticPool cpu .multiply).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  localWindow : ∀ op, Window (localPool cpu op)
  localMatch : ∀ op, readLimbs m (localPool cpu op).base = modulusWords

end Crypto.BlsFp12MulStandard.RISCV64

namespace Crypto.BlsFp12Frobenius.RISCV64

structure FinalTables (cpu : CPU) (m : Crypto.RISCV64.Memory) : Prop where
  negateAligned : (negateSite cpu.pc).toNat % 8 = 0
  tableValid : ∀ t : Table, (t.region cpu.pc).Valid
  powersValue : ∀ i : Fin 6, readFp2 m (laneAddr (powers cpu.pc) i) = table i
  offsets : ∀ i : Fin 6, IndexContents cpu.pc {cpu with mem := m} i
  negModulus : readWords m (Table.region cpu.pc .negPool).base = modulusWords
  poolAlign : ∀ op, (Table.region cpu.pc (.pool op)).base.toNat % 8 = 0
  modulus : ∀ op, readWords m (Table.region cpu.pc (.pool op)).base = modulusWords
  inverse : m.read64 ((Table.region cpu.pc (.pool .multiply)).base + 48#64) = BitVec.ofNat 64 BlsFpMul.negInverse
  powersAligned : (powers cpu.pc).toNat % 8 = 0

end Crypto.BlsFp12Frobenius.RISCV64

namespace Crypto.BlsFp12CyclotomicPow.RISCV64

structure FinalTables (cpu : CPU) (m : Crypto.RISCV64.Memory) : Prop where
  constantsRAM : ∀ i, RAMWindow (constantRegion cpu i).base (constantRegion cpu i).bytes
  constantsAligned : ∀ i, (constantRegion cpu i).base.toNat % 8 = 0
  constantsValid : ∀ i, (constantRegion cpu i).Valid
  identity : (BlsFpNeg.ARM64.readWords m (constantRegion cpu .one).base).value =
    2 ^ 384 % BlsFpNeg.modulus
  modulus : ∀ square : Bool, ∀ op, BlsFpMul.RISCV64.readLimbs m
    (constantRegion cpu (if square then .squarePool op else .multiplyPool op)).base = BlsFpNeg.modulusWords
  localMatch : ∀ op, BlsFpMul.RISCV64.readLimbs m (constantRegion cpu (.localPool op)).base = BlsFpNeg.modulusWords
  localAligned : ∀ op, (constantRegion cpu (.localPool op)).base.toNat % 8 = 0
  inverse : ∀ square : Bool,
    m.read64 ((constantRegion cpu (if square then .squarePool .multiply else .multiplyPool .multiply)).base + 48#64) =
      BitVec.ofNat 64 BlsFpMul.negInverse

end Crypto.BlsFp12CyclotomicPow.RISCV64


namespace Crypto.BlsFinalExponentiation.RISCV64

def tableBase (start : CPU) := start.pc + BitVec.ofInt 64 riscvExponentDelta

inductive Linked (start : CPU) : Addr → List (Array UInt8) → Prop where
  | wrapper : Linked start start.pc riscvInstructions
  | inverse {s : CPU} (pc : s.pc = (inverseAnchor start).pc) (i : BlsFp12Inverse.RISCV64.Image) :
      Linked start (i.address s) i.bytes
  | multiply {s : CPU} (pc : s.pc = (multiplyAnchor start).pc) (i : BlsFp12MulStandard.RISCV64.Image) :
      Linked start (i.address s) i.bytes
  | conjugate {s : CPU} (pc : s.pc = (conjugateAnchor start).pc) (i : BlsFp12Conjugate.RISCV64.Image) :
      Linked start (i.addr s) i.bytes
  | frobenius {s : CPU} (pc : s.pc = (frobeniusAnchor start).pc) (i : BlsFp12Frobenius.RISCV64.Image) :
      Linked start (i.base s.pc) i.bytes
  | power {s : CPU} (pc : s.pc = (powerAnchor start).pc) (i : BlsFp12CyclotomicPow.RISCV64.Image) :
      Linked start (i.address s) i.bytes

def Text (start : CPU) (p : Addr) := ∃ base chunks, Linked start base chunks ∧
  (Region.mk base (byteLength chunks + 2)).Contains p

structure Placed (start : CPU) (m : Crypto.RISCV64.Memory) : Prop where
  loaded : ∀ {b cs}, Linked start b cs → Loaded cs b m
  valid : ∀ {b cs}, Linked start b cs → (Region.mk b (byteLength cs + 2)).Valid
  even : ∀ {b cs}, Linked start b cs → b.toNat % 2 = 0
  place : ∀ {b cs}, Linked start b cs → ChunkCodePlacement cs b m
  inverseTail : ∀ s : CPU, s.pc = (inverseAnchor start).pc →
    ∀ r j, (h : j < (BlsFp12Inverse.RISCV64.fetchSuffix r).size) →
      m.read8 ((BlsFp12Inverse.RISCV64.fetchImage r).address s +
        BitVec.ofNat 64 (byteLength (BlsFp12Inverse.RISCV64.fetchImage r).bytes + j)) =
        (BlsFp12Inverse.RISCV64.fetchSuffix r)[j].toBitVec
  multiplyTail : ∀ s : CPU, s.pc = (multiplyAnchor start).pc →
    ∀ r j, (h : j < (BlsFp12MulStandard.RISCV64.fetchSuffix r).size) →
      m.read8 ((BlsFp12MulStandard.RISCV64.fetchImage r).address s +
        BitVec.ofNat 64 (byteLength (BlsFp12MulStandard.RISCV64.fetchImage r).bytes + j)) =
        (BlsFp12MulStandard.RISCV64.fetchSuffix r)[j].toBitVec
  powerTail : ∀ s : CPU, s.pc = (powerAnchor start).pc →
    ∀ r j, (h : j < (BlsFp12MulStandard.RISCV64.fetchSuffix r).size) →
      m.read8 ((BlsFp12MulStandard.RISCV64.fetchImage r).address (BlsFp12CyclotomicPow.RISCV64.multiplyAnchor s) +
        BitVec.ofNat 64 (byteLength (BlsFp12MulStandard.RISCV64.fetchImage r).bytes + j)) =
        (BlsFp12MulStandard.RISCV64.fetchSuffix r)[j].toBitVec

inductive Constant (start : CPU) (p : Addr) : Prop where
  | exponent (hit : (Region.mk (tableBase start) 24).Contains p)
  | inverse {s : CPU} (pc : s.pc = (inverseAnchor start).pc) (hit : BlsFp12Inverse.RISCV64.constants s p)
  | multiply {s : CPU} (pc : s.pc = (multiplyAnchor start).pc) (hit : BlsFp12MulStandard.RISCV64.constants s p)
  | conjugate {s : CPU} (pc : s.pc = (conjugateAnchor start).pc) (hit : (BlsFp12Conjugate.RISCV64.constants s).Contains p)
  | frobenius {s : CPU} (pc : s.pc = (frobeniusAnchor start).pc) (i : BlsFp12Frobenius.RISCV64.Table)
      (hit : (i.region s.pc).Contains p)
  | power {s : CPU} (pc : s.pc = (powerAnchor start).pc) (i : BlsFp12CyclotomicPow.RISCV64.Constant)
      (hit : (BlsFp12CyclotomicPow.RISCV64.constantRegion s i).Contains p)

structure ConjugateTables (s : CPU) (m : Crypto.RISCV64.Memory) : Prop where
  poolAligned : (BlsFp12Conjugate.RISCV64.constants s).base.toNat % 8 = 0
  constantsValid : (BlsFp12Conjugate.RISCV64.constants s).Valid
  modulus : readWords m (BlsFp12Conjugate.RISCV64.constants s).base = modulusWords

structure Tables (start : CPU) (m : Crypto.RISCV64.Memory) : Prop where
  valid : (Region.mk (tableBase start) 24).Valid
  ram : RAMWindow (tableBase start) 24
  aligned : (tableBase start).toNat % 8 = 0
  exponents : ∀ e : Exponent, m.read64 (tableBase start + BitVec.ofNat 64 e.offset) = BitVec.ofNat 64 e.value
  inv : ∀ s : CPU, s.pc = (inverseAnchor start).pc → BlsFp12Inverse.RISCV64.FinalTables s m
  mul : ∀ s : CPU, s.pc = (multiplyAnchor start).pc → BlsFp12MulStandard.RISCV64.FinalTables s m
  conj : ∀ s : CPU, s.pc = (conjugateAnchor start).pc → ConjugateTables s m
  frob : ∀ s : CPU, s.pc = (frobeniusAnchor start).pc → BlsFp12Frobenius.RISCV64.FinalTables s m
  pow : ∀ s : CPU, s.pc = (powerAnchor start).pc → BlsFp12CyclotomicPow.RISCV64.FinalTables s m

def Writable (l : Layout) (p : Addr) :=
  l.child.Contains p ∨ ∃ i : Slot, i ≠ .input ∧ (i.region l).Contains p

structure Resources (start : CPU) (sc : BorrowScope) (l : Layout) (s : CPU) : Prop where
  placed : Placed start s.mem
  valid : l.Valid
  table : l.table = tableBase start
  slots : ∀ i : Slot, Window (i.region l)
  stack : RAMWindow l.child.base 3728
  data : Tables start s.mem
  tables : ∀ p, Constant start p → s.mem.canRead p 1 = true ∧ ¬sc.exclusive p
  inputs : ∀ i : Slot, Read (i.region l) s.mem
  area : Read l.child s.mem
  write : ∀ p, Writable l p → s.mem.canWrite p 1 = true ∧ ¬Constant start p ∧ ¬Text start p
  cover : ∀ p, Text start p → sc.protected p
  permissions : ScopedPermissions sc s.mem

structure Launch (start : CPU) (sc : BorrowScope) (l : Layout) (st : Stage) (s : CPU) : Prop
    extends AtCall start l st s where
  storage : Resources start sc l s
  inputs : st.site.Inputs l s.mem
  alignedSP : (s.reg 2#5).toNat % 16 = 0
  available : 3728 ≤ (s.reg 2#5).toNat
  returnAligned : (s.reg 1#5).toNat % 2 = 0

end Crypto.BlsFinalExponentiation.RISCV64
