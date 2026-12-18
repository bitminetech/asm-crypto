import Proofs.BlsSimpleSwu.RISCVImage

set_option autoImplicit false
namespace Crypto.BlsSimpleSwu.RISCV64

open Crypto.RISCV64 (CPU Addr Memory)
open Crypto.RISCV64.SailPort (RAMWindow ChunkCodePlacement)
open Crypto.Baseline (Region BorrowScope)
open Crypto.Keccak256 (byteLength)
open Crypto.P256.ModAdd.RISCV64.Linked (Loaded)
open Crypto.HMACSHA256 (stackRegion_valid)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.BlsFpPow.RISCV64.Standard (Window)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpNeg (modulus modulusWords)
open EthLib.Cryptography.Bls.HashToCurve (Aprime Bprime Z)
open BlsFp6Mul (fromFp2 reduced)

structure Constants (s : CPU) (m : Memory) : Prop where
  one : (readLimbs m (literalArea s .one).base).value = 2 ^ 384 % modulus
  coeffA : readPair m (literalArea s .table).base = fromFp2 Aprime
  coeffB : readPair m ((literalArea s .table).base + 96) = fromFp2 Bprime
  coeffZ : readPair m ((literalArea s .table).base + 192) = fromFp2 Z
  square : ∀ op, readLimbs m (literalArea s (.square op)).base = modulusWords
  multiply : ∀ op, readLimbs m (literalArea s (.multiply op)).base = modulusWords
  curve : ∀ op, readLimbs m (literalArea s (.curve op)).base = modulusWords
  half : (readLimbs m (literalArea s .rootHalf).base).value =
    BlsFp6Mul.fromFp ((EthLib.Cryptography.Bls.Fp.ofNat 2).inverse)
  inverseExponent : (readLimbs m (literalArea s .rootInverseExponent).base).value = modulus - 2
  invExponent : (readLimbs m (literalArea s .invExponent).base).value = modulus - 2
  invOne : (readLimbs m (literalArea s .invOne).base).value = BlsFpPow.montgomeryOne
  directModulus : ∀ kind ∈ [Literal.scalarModulus, .addModulus, .invModulus, .invAdd,
      .invNeg, .rootDirect, .rootModulus, .signModulus, .negModulus],
    readLimbs m (literalArea s kind).base = modulusWords
  mulInverse : ∀ kind ∈ [Literal.invModulus, .square .multiply, .multiply .multiply, .rootModulus,
      .signModulus, .curve .multiply],
    m.read64 ((literalArea s kind).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  exponent : (readLimbs m (literalArea s .rootExponent).base).value = Crypto.BlsFpSqrt.exponent
  rootOne : (readLimbs m (literalArea s .rootOne).base).value = Crypto.BlsFpPow.montgomeryOne

structure Resources (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base
  encoded : ∀ i : Image, Loaded i.bytes (i.address cpu) cpu.mem
  placed : ∀ i : Image, ChunkCodePlacement i.bytes (i.address cpu) cpu.mem
  alignedCode : ∀ i : Image, (i.address cpu).toNat % 2 = 0
  validCode : ∀ i, (codeArea cpu i).Valid
  alignedReturn : (cpu.reg 1).toNat % 2 = 0
  stackAvailable : 2544 ≤ (cpu.reg 2).toNat
  stackAligned : (cpu.reg 2).toNat % 16 = 0
  stackRAM : RAMWindow (frame cpu).base 2544
  inputWindow : Window (input cpu)
  outputWindow : Window (output cpu)
  literals : ∀ k, Window (literalArea cpu k)
  stackOutput : (frame cpu).Disjoint (output cpu)
  separated : ∀ p, (scope cpu).exclusive p → ¬(scope cpu).shared p
  readInput : ∀ p, (input cpu).Contains p → cpu.mem.canRead p 1 = true
  writeOutput : ∀ p, (output cpu).Contains p → cpu.mem.canWrite p 1 = true
  readFrame : ∀ p, (frame cpu).Contains p → cpu.mem.canRead p 1 = true
  writeFrame : ∀ p, (frame cpu).Contains p → cpu.mem.canWrite p 1 = true
  readLiteral : ∀ k p, (literalArea cpu k).Contains p → cpu.mem.canRead p 1 = true
  constants : Constants cpu cpu.mem
  canonical : reduced (parameter cpu)

structure Invocation (base : Addr) extends Resources base where
  permissions : ScopedPermissions (scope cpu) cpu.mem

theorem frame_valid {base : Addr} (c : Resources base) : (frame c.cpu).Valid :=
  stackRegion_valid _ _ c.stackAvailable

#print axioms frame_valid

end Crypto.BlsSimpleSwu.RISCV64
