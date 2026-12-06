import Proofs.KzgBlobToPoly.RISCVIteration
import Proofs.KzgBlobToPoly.ReferencePrefix

set_option autoImplicit false

namespace Crypto.Kzg.BlobToPoly.RISCV64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.RISCV64 (CPU Addr)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Kzg.FrSub (ScalarBytes)
open Crypto.Kzg.FrFromDigest (digestAt)
open EthLib.Cryptography.Kzg (fieldElementBytes)
open EthLib.Cryptography.Kzg.Constants (BYTES_PER_FIELD_ELEMENT)
open AES128GHASH.RV64 (octets)

def inputVector {n : Nat} (m : Arm64.Memory) (p : Addr) :
    Vector UInt8 (n * BYTES_PER_FIELD_ELEMENT) :=
  Vector.ofFn fun i => UInt8.ofBitVec (m.read8 (p + BitVec.ofNat 64 i.val))

theorem field_vector {n : Nat} (m : Arm64.Memory) (p : Addr) (i : Fin n) :
    fieldElementBytes (inputVector m p) i = digestAt m (valueArea p n i).base := by
  apply Vector.ext
  intro j hj
  simp only [fieldElementBytes, inputVector, Vector.getElem_ofFn, digestAt, octets,
    Vector.getElem_mk, List.getElem_toArray, List.getElem_map, List.getElem_range, BYTES_PER_FIELD_ELEMENT]
  congr 2
  change p + BitVec.ofNat 64 (i.val * 32 + j) = p + BitVec.ofNat 64 (32 * i.val) + BitVec.ofNat 64 j
  rw [Nat.mul_comm i.val 32, BitVec.ofNat_add, BitVec.add_assoc]

def inputs {base : Addr} (c : Invocation base) : List ScalarBytes :=
  List.ofFn fun i : Fin c.n => fieldElementBytes (inputVector c.cpu.mem (c.cpu.reg 11#5)) i

theorem inputs_length {base : Addr} (c : Invocation base) : (inputs c).length = c.n :=
  List.length_ofFn

theorem inputs_lookup {base : Addr} (c : Invocation base) {i : Nat} (hi : i < c.n) :
    (inputs c)[i]? = some (digestAt c.cpu.mem (inputAt c i).base) := by
  rw [inputs, List.getElem?_ofFn, dif_pos hi, field_vector]
  rfl

theorem digest_same {m n : Arm64.Memory} {r : Region} (valid : r.Valid) (size : 32 ≤ r.bytes)
    (same : ∀ p, r.Contains p → m.cells p = n.cells p) : digestAt m r.base = digestAt n r.base := by
  have bytes : octets m r.base 32 = octets n r.base 32 := by
    unfold octets
    apply List.map_congr_left
    intro j index
    have hj := List.mem_range.mp index
    have member := caller_region_contains_offset r valid j (Nat.lt_of_lt_of_le hj size)
    simp only [Arm64.Memory.read8, same _ member]
  simp only [digestAt, bytes]

theorem input_preserved {base : Addr} {c : Invocation base} {s : CPU}
    {i : Nat} (index : i < c.n) (kept : ∀ p, (inputArea c.cpu c.n).Contains p →
      s.mem.cells p = c.cpu.mem.cells p) :
    digestAt s.mem (inputAt c i).base = digestAt c.cpu.mem (inputAt c i).base :=
  digest_same (value_valid c.inputValid index) (by change 32 ≤ 32; decide) (fun p hit =>
    kept p (value_inside c.inputValid index p hit))

end Crypto.Kzg.BlobToPoly.RISCV64
