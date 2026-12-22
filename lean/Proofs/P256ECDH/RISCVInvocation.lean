import Proofs.P256ECDH.Agreement
import Proofs.P256PointLoad.RISCVAmbient
import Proofs.P256ECDH.RISCVFragments
import Proofs.P256PointMul.RISCVInvocation
import Proofs.P256PointAffine.RISCVInvocation

namespace Crypto.P256.ECDH.RISCV64

open Crypto.P256.PublicKey (orderWords valid)

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.Linked (Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Baseline (Region BorrowScope)
open Crypto.P256.PointLoad.ARM64 (Readable Writable)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.HMACSHA256 (regionSlice stackRegion stackRegion_slice regionSlice_valid regionSlice_inside)
open Crypto.Keccak256 (byteLength)

def frame (s : CPU) : Region := stackRegion (s.reg 2#5) 1392
def peerInput (s : CPU) : Region := ⟨s.reg 10#5, 65⟩
def input (s : CPU) : Region := ⟨s.reg 11#5, 32⟩
def output (s : CPU) : Region := ⟨s.reg 12#5, 32⟩
def constants (base : Addr) : Region := ⟨base + 0x2918#64, 336⟩

def codeRegion (base : Addr) (i : Image) : Region :=
  ⟨(imagesAt base).address i, byteLength ((imagesAt base).bytes i) + 2⟩

def scope (base : Addr) (s : CPU) : BorrowScope where
  shared p := (peerInput s).Contains p ∨ (input s).Contains p ∨ (constants base).Contains p ∨ ∃ i, (codeRegion base i).Contains p
  exclusive p := (frame s).Contains p ∨ (output s).Contains p

structure Initial (base : Addr) (s : CPU) : Prop where
  pc : s.pc = base
  stackAvailable : 1392 ≤ (s.reg 2#5).toNat
  stackAligned : (s.reg 2#5).toNat % 16 = 0
  returnAligned : s.reg 1#5 &&& ~~~(1#64) = s.reg 1#5
  codeAligned : base.toNat % 2 = 0
  peerRead : Readable s.mem (peerInput s)
  peerAligned : (peerInput s).base.toNat % 8 = 0
  framePeer : (frame s).Disjoint (peerInput s)
  outputPeer : (output s).Disjoint (peerInput s)
  loadSeparate : ∀ i, (frame s).Disjoint (PointLoad.RISCV64.Image.region (loadBase base) i)
  loadPlacement : ∀ i : PointLoad.RISCV64.Image,
    Crypto.RISCV64.SailPort.ChunkCodePlacement i.bytes (i.address (loadBase base)) s.mem
  loadExec : ∀ i : PointLoad.RISCV64.Image, s.mem.canExec (i.address (loadBase base)) (byteLength i.bytes + 2) = true
  inputRead : Readable s.mem (input s)
  outputWrite : Writable s.mem (output s)
  memoryRead : Readable s.mem (frame s)
  memoryWrite : Writable s.mem (frame s)
  tableRead : Readable s.mem (constants base)
  tableAligned : (constants base).base.toNat % 8 = 0
  frameInput : (frame s).Disjoint (input s)
  frameOutput : (frame s).Disjoint (output s)
  frameTable : (frame s).Disjoint (constants base)
  inputOutput : (input s).Disjoint (output s)
  outputTable : (output s).Disjoint (constants base)
  orderLiteral : wordsAt s ((constants base).base + 104#64) = orderWords
  prime : readLimbs s.mem (constants base).base = PointLoad.primeWords
  inverse : s.mem.read64 ((constants base).base + 32#64) = 1#64
  one : readLimbs s.mem ((constants base).base + 40#64) = PointLoad.oneWords
  encoding : readLimbs s.mem ((constants base).base + 72#64) = PointLoad.encodingWords
  coefficient : readLimbs s.mem ((constants base).base + 272#64) = PointLoad.coefficientWords
  primeLiteral : (readLimbs s.mem (constants base).base).value = PointAdd.prime
  inverseLiteral : (s.mem.read64 ((constants base).base + 32#64)).toNat = 1
  unitLiteral : (readLimbs s.mem ((constants base).base + 40#64)).value = (EthLib.Cryptography.Secp256r1.Montgomery.ofFin 1).raw.val
  coefficientLiteral : (readLimbs s.mem ((constants base).base + 272#64)).value = PointAdd.coefficient.raw.val
  exponentLiteral : (readLimbs s.mem ((constants base).base + 304#64)).value = PointAffine.exponent
  loaded : Loaded (imagesAt base) s.mem
  codeExtent : ∀ i, (codeRegion base i).Valid
  executable : ∀ i, CodeGrants ((imagesAt base).bytes i) ((imagesAt base).address i) s
  childGeometry : PointMul.RISCV64.Geometry (mulBase base)

theorem mul_frame_slice {s t : CPU} (sp : t.reg 2#5 = s.reg 2#5 - 400#64) :
    PointMul.RISCV64.frame t = regionSlice (frame s) 0 992 := by
  unfold PointMul.RISCV64.frame frame regionSlice stackRegion
  rw [sp]
  simp only [BitVec.add_zero]
  apply congrArg (fun p => (⟨p, 992⟩ : Region))
  bv_omega

theorem affine_frame_slice {s t : CPU} (sp : t.reg 2#5 = s.reg 2#5 - 400#64) :
    PointAffine.RISCV64.stackBuffer t = regionSlice (frame s) 592 400 := by
  unfold PointAffine.RISCV64.stackBuffer frame regionSlice stackRegion
  change (⟨t.reg 2#5 - 400#64, 400⟩ : Region) = ⟨s.reg 2#5 - 1392#64 + 592#64, 400⟩
  rw [sp]
  apply congrArg (fun p => (⟨p, 400⟩ : Region))
  bv_omega

theorem local_base {s t : CPU} (sp : t.reg 2#5 = s.reg 2#5 - 400#64) (offset : Nat) :
    (regionSlice (frame s) (992 + offset) 0).base = t.reg 2#5 + BitVec.ofNat 64 offset := by
  unfold regionSlice frame stackRegion
  rw [sp, BitVec.ofNat_add]
  bv_omega

theorem scalar_table (base : Addr) :
    PointMul.RISCV64.tableAt (mulBase base) = regionSlice (constants base) 0 304 := by
  unfold PointMul.RISCV64.tableAt mulBase constants regionSlice
  simp [ECDHImage.RISCV64.mulTarget, BitVec.add_assoc]

theorem affine_tables (base : Addr) :
    PointAffine.RISCV64.modulusTable (affineBase base) = regionSlice (constants base) 0 104 ∧
    PointAffine.RISCV64.exponentTable (affineBase base) = regionSlice (constants base) 304 32 := by
  simp [PointAffine.RISCV64.modulusTable, PointAffine.RISCV64.exponentTable, affineBase,
    ECDHImage.RISCV64.affineTarget, constants, regionSlice, BitVec.add_assoc]

end Crypto.P256.ECDH.RISCV64
