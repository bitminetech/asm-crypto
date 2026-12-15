import Proofs.Secp256k1PointMul.RISCVLoop
import Proofs.Secp256k1PointMul.RISCVSeed

namespace Crypto.Secp256k1.PointMul.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Loaded Replay)
open Crypto.Poly1305.RISCV64 (CodeGrants aligned_add)
open Crypto.P256.PointLoad.ARM64 (Readable Writable)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (stackRegion stackRegion_aligned regionSlice regionSlice_valid regionSlice_inside
  regionSlices_disjoint disjoint_subsets)
open Crypto.Keccak256 (byteLength)

set_option maxRecDepth 17000
set_option maxHeartbeats 5000000

def frame (s : CPU) : Region := stackRegion (s.reg 2#5) 992
def input (s : CPU) : Region := ⟨s.reg 10#5, 96⟩
def exponent (s : CPU) : Region := ⟨s.reg 11#5, 32⟩
def output (s : CPU) : Region := ⟨s.reg 12#5, 96⟩
def saved (s : CPU) : Region := ⟨Crypto.Poly1305.RISCV64.savedBase s, 104⟩

def codeRegion (base : Addr) (i : Image) : Region :=
  ⟨(imagesAt base).address i, byteLength ((imagesAt base).bytes i) + 2⟩

structure Invocation (base : Addr) (s : CPU) : Prop where
  pc : s.pc = base
  stackAvailable : 992 ≤ (s.reg 2#5).toNat
  stackAligned : (s.reg 2#5).toNat % 16 = 0
  returnAligned : s.reg 1#5 &&& ~~~(1#64) = s.reg 1#5
  inputRead : Readable s.mem (input s)
  exponentRead : Readable s.mem (exponent s)
  outputWrite : Writable s.mem (output s)
  stackRead : Readable s.mem (frame s)
  stackWrite : Writable s.mem (frame s)
  table : Readable s.mem (tableAt base)
  inputAligned : (input s).base.toNat % 8 = 0
  scalarAligned : (exponent s).base.toNat % 8 = 0
  targetAligned : (output s).base.toNat % 8 = 0
  tableAligned : (tableAt base).base.toNat % 8 = 0
  separate : (output s).Disjoint (input s)
  separateScalar : (output s).Disjoint (exponent s)
  frameInput : (frame s).Disjoint (input s)
  frameScalar : (frame s).Disjoint (exponent s)
  frameOutput : (frame s).Disjoint (output s)
  frameTable : (frame s).Disjoint (tableAt base)
  outputTable : (output s).Disjoint (tableAt base)
  tablePrime : (readLimbs s.mem (tableAt base).base).value = PointAdd.prime
  tableInverse : (s.mem.read64 ((tableAt base).base + 32#64)).toNat = 0xd838091dd2253531
  tableCoefficient : (readLimbs s.mem ((tableAt base).base + 272#64)).value = PointAdd.coefficient.raw.val
  tableOne : (readLimbs s.mem ((tableAt base).base + 40#64)).value = infinity.y.raw.val
  loaded : Loaded (imagesAt base) s.mem
  codeExtent : ∀ i, (codeRegion base i).Valid
  executable : ∀ i, CodeGrants ((imagesAt base).bytes i) ((imagesAt base).address i) s
  geometry : Geometry base

theorem saved_slice (s : CPU) : saved s = regionSlice (frame s) 880 104 := by
  unfold frame
  rw [Crypto.HMACSHA256.stackRegion_slice _ _ _ _ (by decide)]
  rfl

theorem inner_slice {s t : CPU} (stack : t.reg 2#5 = s.reg 2#5 - 400#64) :
    workspace t = regionSlice (frame s) 0 880 := by
  unfold workspace frame
  rw [Crypto.HMACSHA256.stackRegion_slice _ _ _ _ (by decide), stack]
  change (⟨s.reg 2#5 - 400#64 + 288#64 - 880#64, 880⟩ : Region) = ⟨s.reg 2#5 - 992#64, 880⟩
  congr 1
  bv_omega

theorem Invocation.frame_aligned {base : Addr} {s : CPU} (c : Invocation base s) :
    (frame s).base.toNat % 8 = 0 := by
  have exact16 := stackRegion_aligned (s.reg 2#5) 992 c.stackAligned (by decide) c.stackAvailable
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (by decide : 8 ∣ 16) (Nat.dvd_of_mod_eq_zero exact16))

theorem Invocation.save_granted {base : Addr} {s : CPU} (c : Invocation base s) :
    Crypto.X25519.Invert.RISCV64.DataGrants saveCode s := by
  apply save_grants
  intro j
  have within : 880 + 8 * j.val + 8 ≤ (frame s).bytes := by
    change _ ≤ 992
    have := j.isLt
    omega
  have got := PointAdd.RISCV64.write64_granted _ _ c.stackWrite c.frame_aligned _ (by omega) within
  have addr : (frame s).base + BitVec.ofNat 64 (880 + 8*j.val) =
      s.reg 2#5 - 112#64 + BitVec.ofNat 64 (8*j.val) := by
    unfold frame stackRegion
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    change s.reg 2#5 - 992#64 + 880#64 + BitVec.ofNat 64 (8*j.val) = _
    bv_omega
  rwa [addr] at got

end Crypto.Secp256k1.PointMul.RISCV64
