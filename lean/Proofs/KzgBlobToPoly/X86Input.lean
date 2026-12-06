import Proofs.KzgBlobToPoly.X86Iteration
import Proofs.KzgBlobToPoly.ReferencePrefix

set_option autoImplicit false

namespace Crypto.Kzg.BlobToPoly.X86_64

open Crypto.Baseline Crypto.ARM64.Imported
open X86
open Crypto.X86_64 (byteView)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Kzg.FrSub (ScalarBytes)
open Crypto.Kzg.FrFromDigest (digestAt)
open EthLib.Cryptography.Kzg (fieldElementBytes)
open EthLib.Cryptography.Kzg.Constants (BYTES_PER_FIELD_ELEMENT)
open AES128GHASH.RV64 (octets)

def inputVector {n : Nat} (m : Mem) (p : Val) :
    Vector UInt8 (n * BYTES_PER_FIELD_ELEMENT) :=
  Vector.ofFn fun i => UInt8.ofBitVec (m.read (p + BitVec.ofNat 64 i.val))

theorem field_vector {n : Nat} (m : Mem) (p : Val) (i : Fin n) :
    fieldElementBytes (inputVector m p) i = digestAt (byteView m) (valueArea p n i).base := by
  apply Vector.ext
  intro j hj
  simp only [fieldElementBytes, inputVector, Vector.getElem_ofFn, digestAt, octets,
    Vector.getElem_mk, List.getElem_toArray, List.getElem_map, List.getElem_range, BYTES_PER_FIELD_ELEMENT]
  congr 2
  change p + BitVec.ofNat 64 (i.val * 32 + j) = p + BitVec.ofNat 64 (32 * i.val) + BitVec.ofNat 64 j
  rw [Nat.mul_comm i.val 32, BitVec.ofNat_add, BitVec.add_assoc]

def inputs {base : Val} (c : Invocation base) : List ScalarBytes :=
  List.ofFn fun i : Fin c.n => fieldElementBytes (inputVector c.cpu.mem (c.cpu.regs.get .rsi)) i

theorem inputs_length {base : Val} (c : Invocation base) : (inputs c).length = c.n :=
  List.length_ofFn

theorem inputs_lookup {base : Val} (c : Invocation base) {i : Nat} (hi : i < c.n) :
    (inputs c)[i]? = some (digestAt (byteView c.cpu.mem) (inputAt c i).base) := by
  rw [inputs, List.getElem?_ofFn, dif_pos hi, field_vector]
  rfl

theorem input_preserved {base : Val} {c : Invocation base} {s : Cpu}
    {i : Nat} (index : i < c.n) (kept : ∀ p, (inputArea c.cpu c.n).Contains p →
      s.mem.read p = c.cpu.mem.read p) :
    digestAt (byteView s.mem) (inputAt c i).base = digestAt (byteView c.cpu.mem) (inputAt c i).base :=
  digest_same (value_valid c.inputValid index) (by change 32 ≤ 32; decide) (fun p hit =>
    kept p (value_inside c.inputValid index p hit))

end Crypto.Kzg.BlobToPoly.X86_64
