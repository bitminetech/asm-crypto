import Proofs.Secp256k1Decompress.RISCVGeometry

namespace Crypto.Secp256k1.Decompress.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.RISCV64.Linked (Replay)
open Crypto.HMACSHA256 (frame_base_end regionSlices_disjoint)
open Crypto.P256.PointLoad (read_limbs_on read_word_on)
open Crypto.Secp256k1.ModPow.RISCV64 (Readable Writable)

open Crypto.Secp256k1.PointAdd (prime)

structure Tables (base : BitVec 64) (s : CPU) : Prop where
  primeWord : (readLimbs s.mem (modulusTable base).base).value = prime
  inverseWord : (s.mem.read64 ((modulusTable base).base + 32#64)).toNat = 0xd838091dd2253531
  oneWord : (readLimbs s.mem ((modulusTable base).base + 40#64)).value = Crypto.P256.ModPow.encodeMont prime 1
  rSquared : (readLimbs s.mem ((modulusTable base).base + 72#64)).value = Crypto.P256.ModMul.radix ^ 2 % prime
  sevenWord : (readLimbs s.mem (sevenTable base).base).value = LiftX.montgomery 7
  exponentWord : (readLimbs s.mem (exponentTable base).base).value = LiftX.exponent
  affinePrimeWord : (readLimbs s.mem (affineModulusTable base).base).value = prime
  affineInverseWord : (s.mem.read64 ((affineModulusTable base).base + 32#64)).toNat = 0xd838091dd2253531
  affineOneWord : (readLimbs s.mem ((affineModulusTable base).base + 40#64)).value = Crypto.P256.ModPow.encodeMont prime 1
  affineExponentWord : (readLimbs s.mem (affineExponentTable base).base).value = PointAffine.exponent

theorem Invocation.tables {base : BitVec 64} {s : CPU} (c : Invocation base s) {u : CPU}
    (frame : sameOutside s u) : Tables base u := by
  have holds (r : Region) (sep : (stackBuffer s).Disjoint r) (p : BitVec 64) (h : r.Contains p) :
      u.mem.cells p = s.mem.cells p :=
    frame p (fun bad => sep p ⟨bad,h⟩)
  have primeWord := read_limbs_on c.table.extent (holds _ c.stackTable) 0 (by change 0 + 32 ≤ 104; decide)
  simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at primeWord
  have inverseWord := read_word_on c.table.extent (holds _ c.stackTable) 32 (by change 32 + 8 ≤ 104; decide)
  have oneWord := read_limbs_on c.table.extent (holds _ c.stackTable) 40 (by change 40 + 32 ≤ 104; decide)
  have rSquared := read_limbs_on c.table.extent (holds _ c.stackTable) 72 (by change 72 + 32 ≤ 104; decide)
  have sevenWord := read_limbs_on c.seven.extent (holds _ c.stackSeven) 0 (by change 0 + 32 ≤ 32; decide)
  simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at sevenWord
  have exponentWord := read_limbs_on c.exp.extent (holds _ c.stackExponent) 0 (by change 0 + 32 ≤ 32; decide)
  simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at exponentWord
  have affinePrimeWord := read_limbs_on c.affineTable.extent (holds _ c.affineStackTable) 0 (by change 0 + 32 ≤ 104; decide)
  simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at affinePrimeWord
  have affineInverseWord := read_word_on c.affineTable.extent (holds _ c.affineStackTable) 32 (by change 32 + 8 ≤ 104; decide)
  have affineOneWord := read_limbs_on c.affineTable.extent (holds _ c.affineStackTable) 40 (by change 40 + 32 ≤ 104; decide)
  have affineExponentWord := read_limbs_on c.affineExp.extent (holds _ c.affineStackExponent) 0 (by change 0 + 32 ≤ 32; decide)
  simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at affineExponentWord
  exact ⟨(congrArg Crypto.P256.ModAdd.Words.value primeWord).trans c.primeWord,
    (congrArg BitVec.toNat inverseWord).trans c.inverseWord,
    (congrArg Crypto.P256.ModAdd.Words.value oneWord).trans c.oneWord,
    (congrArg Crypto.P256.ModAdd.Words.value rSquared).trans c.rSquared,
    (congrArg Crypto.P256.ModAdd.Words.value sevenWord).trans c.sevenWord,
    (congrArg Crypto.P256.ModAdd.Words.value exponentWord).trans c.exponentWord,
    (congrArg Crypto.P256.ModAdd.Words.value affinePrimeWord).trans c.affinePrimeWord,
    (congrArg BitVec.toNat affineInverseWord).trans c.affineInverseWord,
    (congrArg Crypto.P256.ModAdd.Words.value affineOneWord).trans c.affineOneWord,
    (congrArg Crypto.P256.ModAdd.Words.value affineExponentWord).trans c.affineExponentWord⟩

end Crypto.Secp256k1.Decompress.RISCV64
