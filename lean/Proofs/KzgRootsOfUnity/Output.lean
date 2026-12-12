import Proofs.KzgRootsOfUnity.Reference
import Proofs.KzgFrPow.RISCVInitValues
import Proofs.HMACSHA256.RegionSlice

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity

open Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.Kzg.FrInverse (encodeValue encode_one)
open Crypto.Kzg.FrPow.RISCV64 (block_read_same)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open EthLib.Base.ByteOrder (toLE)
open EthLib.Cryptography.Bls (Fr)
open EthLib.Cryptography.Kzg (computeRootsOfUnity)

def outputRegion (pointer : Address) (order : Nat) : Region := ⟨pointer, 32 * order⟩

def element (pointer : Address) (i : Nat) : Region :=
  regionSlice (outputRegion pointer 0) (32 * i) 32

theorem element_valid {p : Address} {order i : Nat} (extent : (outputRegion p order).Valid)
    (index : i < order) : (element p i).Valid :=
  regionSlice_valid (outputRegion p order) _ _ extent (by change 32 * i + 32 ≤ 32 * order; omega)

theorem element_contains {p q : Address} {order i : Nat} (extent : (outputRegion p order).Valid)
    (index : i < order) (h : (element p i).Contains q) : (outputRegion p order).Contains q :=
  regionSlice_inside (outputRegion p order) _ _ extent (by change 32 * i + 32 ≤ 32 * order; omega) _ h

theorem elements_disjoint {p : Address} {order i j : Nat} (extent : (outputRegion p order).Valid)
    (ordered : i < j) (index : j < order) : (element p i).Disjoint (element p j) :=
  regionSlices_disjoint (outputRegion p order) _ _ _ _ extent (by omega) (by change 32 * j + 32 ≤ 32 * order; omega)

def Prefix (m : Arm64.Memory) (p : Address) (order count : Nat) : Prop :=
  ∀ i < count, (readLimbs m (element p i).base).value = encodeValue (Fr.powNat (root order) i)

theorem prefix_one {m : Arm64.Memory} {p : Address} {order : Nat}
    (first : (readLimbs m p).value = Crypto.Kzg.FrInverse.radix % Crypto.Kzg.FrSub.modulus) : Prefix m p order 1 := by
  intro i bound
  have atZero : i = 0 := by omega
  subst i
  simp only [element, regionSlice, outputRegion, Nat.mul_zero, show (BitVec.ofNat 64 0) = 0#64 from rfl, BitVec.add_zero, Fr.powNat_zero]
  rw [encode_one]
  exact first

theorem prefix_step {before after : Arm64.Memory} {p : Address} {order i : Nat}
    (extent : (outputRegion p order).Valid) (index : i < order) (previous : Prefix before p order i)
    (write : (readLimbs after (element p i).base).value = encodeValue (Fr.powNat (root order) i))
    (frame : ∀ q, (outputRegion p order).Contains q → ¬(element p i).Contains q → after.cells q = before.cells q) :
    Prefix after p order (i + 1) := by
  intro j bound
  by_cases current : j = i
  · exact current.symm ▸ write
  · have earlier : j < i := by omega
    have apart := elements_disjoint extent earlier index
    have same := block_read_same (element p j) (element_valid extent (earlier.trans index))
      (by rfl : 32 ≤ (element p j).bytes) (fun q h => frame q (element_contains extent (earlier.trans index) h) (fun hit => apart q ⟨h, hit⟩))
    exact (congrArg Crypto.P256.ModAdd.Words.value same).trans (previous j earlier)

theorem next_power (order i : Nat) (positive : 0 < i) :
    Fr.powNat (root order) (i - 1) * root order = Fr.powNat (root order) i := by
  have index : i - 1 + 1 = i := by omega
  conv_rhs => rw [← index, Fr.powNat_succ]
  exact Fr.mul_comm _ _

theorem prefix_reference {m : Arm64.Memory} {p : Address} {order : Nat}
    (complete : Prefix m p order order) (i : Fin order) :
    toLE 32 (readLimbs m (element p i.val).base).value =
      (reference order)[i.val]'(by rw [size_reference]; exact i.isLt) := by
  rw [complete i.val i.isLt, reference_at]
  rfl

theorem prefix_canonical {m : Arm64.Memory} {p : Address} {order : Nat}
    (complete : Prefix m p order order) (i : Fin order) :
    (readLimbs m (element p i.val).base).value < Crypto.Kzg.FrSub.modulus := by
  rw [complete i.val i.isLt]
  exact FrInverse.encoded_canonical _

theorem prefix_decodes {m : Arm64.Memory} {p : Address} {order : Nat}
    (complete : Prefix m p order order) (i : Fin order) :
    FrInverse.decode (toLE 32 (readLimbs m (element p i.val).base).value) =
      (computeRootsOfUnity order)[i.val]'(by simpa using i.isLt) := by
  rw [prefix_reference complete i]
  exact decode_reference_at order i

def TableContract (m : Arm64.Memory) (p : Address) (order : Nat) : Prop :=
  ∀ i : Fin order,
    let word := (readLimbs m (element p i.val).base).value
    word < Crypto.Kzg.FrSub.modulus ∧
    toLE 32 word = (reference order)[i.val]'(by rw [size_reference]; exact i.isLt) ∧
    FrInverse.decode (toLE 32 word) = (computeRootsOfUnity order)[i.val]'(by simpa using i.isLt)

theorem prefix_contract {m : Arm64.Memory} {p : Address} {order : Nat} (table : Prefix m p order order) :
    TableContract m p order :=
  fun i => ⟨prefix_canonical table i, prefix_reference table i, prefix_decodes table i⟩

end Crypto.Kzg.RootsOfUnity
