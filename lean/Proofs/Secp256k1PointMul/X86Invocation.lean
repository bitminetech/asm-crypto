import Proofs.Secp256k1PointMul.X86Boundary
import Proofs.Secp256k1PointMul.X86WorkReplay

namespace Crypto.Secp256k1.PointMul.X86_64

open X86
open Crypto.Baseline (Authority Region)
open Crypto.HMACSHA256 (stackRegion stackRegion_slice regionSlice)
open Crypto.P256.PointLoad.X86_64 (Readable Writable)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.X86_64 (byteView)
open Crypto.Keccak256 (byteLength)

def frame (s : Cpu) : Region := stackRegion (s.regs.get .rsp) 912
def input (s : Cpu) : Region := ⟨s.regs.get .rdi, 96⟩
def exponent (s : Cpu) : Region := ⟨s.regs.get .rsi, 32⟩
def output (s : Cpu) : Region := ⟨s.regs.get .rdx, 96⟩
def saved (s : Cpu) : Region := ⟨s.regs.get .rsp - 48#64, 48⟩
def returnSlot (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩

def codeRegion (base : Val) (r : Image) : Region :=
  ⟨(family base).address r, byteLength ((family base).bytes r)⟩

structure Invocation (base : Val) (a : Authority) (s : Cpu) : Prop where
  pc : s.rip = base
  live : s.ms = none
  aligned : (s.regs.get .rsp).toNat % 16 = 8
  inputRead : Readable a (input s)
  exponentRead : Readable a (exponent s)
  outputWrite : Writable a (output s)
  stackRead : Readable a (frame s)
  stackWrite : Writable a (frame s)
  returnRead : Readable a (returnSlot s)
  returnCanonical : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  tableRead : Readable a (tableAt base)
  tableReadonly : ∀ p, (tableAt base).Contains p → ¬a.writable p
  separate : (output s).Disjoint (input s)
  separateScalar : (output s).Disjoint (exponent s)
  inputAligned : (input s).base.toNat % 8 = 0
  scalarAligned : (exponent s).base.toNat % 8 = 0
  targetAligned : (output s).base.toNat % 8 = 0
  frameInput : (frame s).Disjoint (input s)
  frameExponent : (frame s).Disjoint (exponent s)
  frameOutput : (frame s).Disjoint (output s)
  frameTable : (frame s).Disjoint (tableAt base)
  frameReturn : (frame s).Disjoint (returnSlot s)
  outputReturn : (output s).Disjoint (returnSlot s)
  outputTable : (output s).Disjoint (tableAt base)
  primeWord : (readLimbs (byteView s.mem) (tableAt base).base).value = PointAdd.prime
  inverseWord : (s.mem.readSize .q ((tableAt base).base + 32#64)).toNat = 0xd838091dd2253531
  coefficientWord : (readLimbs (byteView s.mem) ((tableAt base).base + 272#64)).value = PointAdd.coefficient.raw.val
  oneWord : (readLimbs (byteView s.mem) ((tableAt base).base + 40#64)).value = infinity.y.raw.val
  code : ∀ i, loaded ((family base).bytes i) ((family base).address i) s
  executable : ∀ i, CodeAuthority ((family base).bytes i) ((family base).address i) a
  extents : ∀ i, (codeRegion base i).Valid
  canonicalCode : ∀ n : Nat, n ≤ 0x1238 → canonical (base + BitVec.ofNat 64 n) = true

theorem saved_slice (s : Cpu) : saved s = regionSlice (frame s) 864 48 := by
  unfold frame
  rw [stackRegion_slice _ _ _ _ (by decide)]
  rfl

theorem inner_slice {s t : Cpu} (stack : t.regs.get .rsp = s.regs.get .rsp - 344#64) :
    workspace t = regionSlice (frame s) 0 856 := by
  unfold workspace frame
  rw [stackRegion_slice _ _ _ _ (by decide), stack]
  change (⟨s.regs.get .rsp - 344#64 + 288#64 - 856#64, 856⟩ : Region) = ⟨s.regs.get .rsp - 912#64, 856⟩
  congr 1
  bv_omega

end Crypto.Secp256k1.PointMul.X86_64
