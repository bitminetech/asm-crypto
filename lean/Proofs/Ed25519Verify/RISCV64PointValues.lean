import Proofs.Ed25519Verify.RISCV64MultiplyAdmission
import Proofs.Ed25519Verify.RISCV64KeyStage

namespace Crypto.Ed25519.Verify.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint)
open Crypto.Ed25519.PointDecode (decodeCalls decodeCalls_value decodeCalls_coordinates Represents)
open Crypto.Ed25519.PointDecode.RISCV64 (AmbientResult SuccessfulPoint)
open Crypto.Ed25519.FePow.RISCV64 (fieldAt)
open Crypto.Ed25519.PointAdd.RISCV64 (pointAt)
open Crypto.Ed25519.PointEncode (coordinate residue)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Reference.Ed25519VerifyRFC (decode)
open EthLib.Base.ByteOrder (ofLE)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem pointCoordinate (s : CPU) (p : Addr) (i : Fin 4) :
    coordinate (pointAt s p) i = fieldAt s (p + BitVec.ofNat 64 (i.val * 32)) :=
  Crypto.Ed25519.PointAdd.RISCV64.coordinateMemory s p i

theorem slotPoint_eq {root a b : CPU} (off : Nat)
    (aSP : a.reg 2#5 = root.reg 2#5 - 720#64) (bSP : b.reg 2#5 = root.reg 2#5 - 720#64)
    (ram : RAMWindow (rootFrame root).base 2000) (fits : 1280 + off + 128 ≤ 2000)
    (each : ∀ p, (regionSlice (rootFrame root) (1280 + off) 128).Contains p →
      a.mem.read8 p = b.mem.read8 p) :
    pointAt a (a.reg 2#5 + BitVec.ofNat 64 off) = pointAt b (b.reg 2#5 + BitVec.ofNat 64 off) := by
  apply Vector.ext
  intro i hi
  rw [PointAdd.RISCV64.pointAt, Vector.getElem_ofFn, PointAdd.RISCV64.pointAt, Vector.getElem_ofFn,
    bSP, ← aSP]
  apply congrArg UInt8.ofBitVec
  apply each
  rw [slotSlice aSP]
  exact caller_region_contains_offset _ (by
    rw [← slotSlice aSP]
    exact (ram.offset fits (by decide)).noWrap) i hi

theorem decoded_point {base root entry out x y z t}
    (abi : DecodeEntry base root entry)
    (res : AmbientResult (decoderScope (base + 0xe90#64) entry) entry out
      (decodeCalls (publicKeyBytes root)))
    (h : decodeCalls (publicKeyBytes root) = some (x,y,z,t)) :
    ∃ key, ∃ valid : PointEncode.WellFormed (pointAt out (out.reg 2#5)),
      decode (publicKeyBytes root) = some key ∧ PointMul.normalize (pointAt out (out.reg 2#5)) valid = key := by
  have answer := res.point x y (by rw [h]; rfl)
  have ptr : out.reg 2#5 = entry.reg 11#5 := answer.sp.trans abi.output.symm
  have coords (i : Fin 4) : coordinate (pointAt out (out.reg 2#5)) i =
      fieldAt out (entry.reg 11#5 + BitVec.ofNat 64 (i.val * 32)) := by rw [pointCoordinate, ptr]
  have dec := decodeCalls_value (publicKeyBytes root)
  rw [h] at dec
  have represented : Represents (ofLE x) (ofLE y) (pointAt out (out.reg 2#5)) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [coords 0]
      change ofLE (fieldAt out (entry.reg 11#5 + 0#64)) = ofLE x
      rw [BitVec.add_zero, answer.abscissa]
    · rw [coords 1]
      exact congrArg ofLE answer.ordinate
    · rw [coords 2]
      exact (congrArg ofLE answer.projectiveOne).trans (by decide +kernel)
    · unfold residue
      rw [coords 3]
      change ofLE (fieldAt out (entry.reg 11#5 + 96#64)) % PointEncode.prime =
        PointDecode.reduce (ofLE x * ofLE y)
      rw [answer.product]
      exact Crypto.Ed25519.FeMul.reference_rfc x y
  exact decode_result dec.symm represented

end Crypto.Ed25519.Verify.RISCV64
