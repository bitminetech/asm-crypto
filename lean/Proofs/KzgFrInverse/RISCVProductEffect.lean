import Proofs.KzgFrInverse.RISCVProductTrace
import Proofs.KzgFrInverse.RISCVProductRun

namespace Crypto.Kzg.FrInverse.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline
open Crypto.Kzg.FrMul.RISCV64 (Footprints SerialResult resultRegion stackRegion
  leftRegion rightRegion serial_effect save_outside)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.RISCV64 (readLimbs writeLimbs)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta)
open EthLib.Cryptography.Bls (Fr)

theorem multiply_preserves_cells {s out : CPU} {answer : Words} (areas : Footprints s)
    (effect : SerialResult s out answer) (p : Addr)
    (scratch : ¬(stackRegion s).Contains p) (dest : ¬(resultRegion s).Contains p) :
    out.mem.cells p = s.mem.cells p := by
  have bypass := caller_outside_delta (resultRegion s) areas.result p dest
  have offset : 8 * 4 ≤ (p - (resultRegion s).base).toNat := bypass
  rw [effect.memory, writeLimbs]
  exact (writeWords_outside _ _ _ 4 p offset).trans (save_outside s areas.stack p scratch)

theorem ProductSite.entered_memory (site : ProductSite) (s : CPU) :
    (site.entered s).mem = s.mem := by
  have result := site.entry s (s.pc - BitVec.ofNat 64 site.prepareOffset) (by rw [BitVec.sub_add_cancel])
  exact result.2.2.2.2.2.1

theorem ProductSite.entered_operands (site : ProductSite) {base : Addr} {s : CPU}
    (pc : s.pc = base + BitVec.ofNat 64 site.prepareOffset) :
    (leftRegion (site.entered s)).base = s.reg 2#5 ∧
      (rightRegion (site.entered s)).base = s.reg 2#5 + site.rightOffset ∧
      (resultRegion (site.entered s)).base = s.reg 2#5 := by
  obtain ⟨dst, left, right, _, _, _, _⟩ := site.entry s base pc
  exact ⟨left, right, dst⟩

theorem ProductSite.output_value (site : ProductSite) {base : Addr} {s out : CPU} {answer : Words}
    (pc : s.pc = powerBase base + BitVec.ofNat 64 site.prepareOffset)
    (areas : Footprints (site.entered s)) (result : SerialResult (site.entered s) out answer) (a b : Fr)
    (left : (readLimbs s.mem (s.reg 2#5)).value = encodeValue a)
    (right : (readLimbs s.mem (s.reg 2#5 + site.rightOffset)).value = encodeValue b) :
    (readLimbs out.mem (s.reg 2#5)).value = encodeValue (a * b) := by
  obtain ⟨argL, argR, dst⟩ := site.entered_operands pc
  have mem := site.entered_memory s
  have value := product_value areas result a b
    (by rw [mem, argL]; exact left)
    (by rw [mem, argR]; exact right)
  rwa [dst] at value

end Crypto.Kzg.FrInverse.RISCV64
