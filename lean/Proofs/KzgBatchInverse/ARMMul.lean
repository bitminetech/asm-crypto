import Proofs.KzgBatchInverse.Pass
import Proofs.KzgFrMul.ARMEqual

namespace Crypto.Kzg.BatchInverse.ARM64.Multiply
open Crypto.Baseline (Address Region)
open Crypto.Kzg.FrInverse (encodeValue encode_mul)
open Crypto.Kzg.FrMul.ARM64
open EthLib.Cryptography.Bls (Fr)

set_option maxRecDepth 26000
set_option maxHeartbeats 3800000
variable {base : Address}

open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (ReadBlock readLimbs writeLimbs)
open Crypto.ARM64.Imported (caller_region_read caller_region_write)
open Crypto.Kzg.FrMul (referenceValue referenceBytes)
open EthLib.Base.ByteOrder (ofLE toLE ofLE_toLE)

private theorem readable_block {r : Region} {m : Arm64.Memory} (size : 32 ≤ r.bytes)
    (h : Readable r m) : ReadBlock m r.base := by
  have each (off : Nat) (fit : off + 8 ≤ 32) : m.canRead (r.base + BitVec.ofNat 64 off) 8 = true :=
    caller_region_read _ _ h.valid h.read off 8 (Nat.le_trans fit size)
  exact ⟨by simpa using each 0 (by decide), each 8 (by decide), each 16 (by decide), each 24 (by decide)⟩

theorem operands {base : Address} (call : Invocation base) : Operands call.cpu := by
  have write (off : Nat) (fit : off + 8 ≤ 32) :
      call.cpu.mem.canWrite (call.cpu.readReg64 .x2 + BitVec.ofNat 64 off) 8 = true :=
    caller_region_write _ _ call.resultValid call.writable off 8 fit
  have pool : constantAddr call.cpu = (modulusRegion base).base := by
    simp [constantAddr, modulusRegion, call.pc]
  exact ⟨readable_block (by change 32 ≤ 32; exact Nat.le_refl _) call.left,
    readable_block (by change 32 ≤ 32; exact Nat.le_refl _) call.right,
    by rw [pool]; exact readable_block (by change 32 ≤ 40; decide) call.constants,
    by rw [pool]; exact call.constantsMatch,
    by rw [pool]; exact caller_region_read _ _ call.constants.valid call.constants.read 32 8 (by change 40 ≤ 40; decide),
    by rw [pool]; exact call.inverseMatch,
    ⟨by simpa using write 0 (by decide), write 8 (by decide), write 16 (by decide), write 24 (by decide)⟩,
    call.rightBound⟩


theorem effect (c : Invocation base) (a b : Fr)
    (l : residue c.cpu.mem (leftRegion c.cpu).base = encodeValue a)
    (r : residue c.cpu.mem (rightRegion c.cpu).base = encodeValue b) :
    Stored (resultRegion c.cpu) c.cpu.mem (execute c.cpu).mem (encodeValue (a*b)) := by
  obtain ⟨w,wrote,value,_⟩ := serial_effect c.cpu (operands c)
  have decode (w : Words) : ofLE (toLE 32 w.value) = w.value := by
    rw [ofLE_toLE]
    exact Nat.mod_eq_of_lt w.value_lt
  rw [referenceBytes,decode,decode] at value
  have answer := congrArg ofLE value
  rw [decode,ofLE_toLE] at answer
  change w.value = referenceValue (residue c.cpu.mem (leftRegion c.cpu).base)
    (residue c.cpu.mem (rightRegion c.cpu).base) % _ at answer
  rw [l,r,encode_mul,Nat.mod_eq_of_lt ((Crypto.Kzg.FrInverse.encoded_canonical _).trans
    (by decide +kernel : Crypto.Kzg.FrSub.modulus < 256 ^ 32))] at answer
  rw [execute,wrote,← answer]
  exact stored_limbs _ _ c.resultValid rfl w

end Crypto.Kzg.BatchInverse.ARM64.Multiply
