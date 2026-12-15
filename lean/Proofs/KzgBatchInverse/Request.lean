import Proofs.KzgBatchInverse.Scalar
import Proofs.ModularAdd.ARMMemory
import Proofs.HMACSHA256.RegionSlice

namespace Crypto.Kzg.BatchInverse
open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Kzg.FrInverse (encodeValue decodeValue)
open Crypto.Kzg.FrSub (modulus)
open EthLib.Cryptography.Bls (Fr)

def slot (area : Region) (i : Nat) := regionSlice area (32*i) 32

def residue (m : Arm64.Memory) (p : Address) := (readLimbs m p).value

def words (area : Region) (m : Arm64.Memory) (i : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => residue m (slot area i).base :: words area m (i+1) n

theorem words_length (a : Region) (m : Arm64.Memory) (i n : Nat) :
    (words a m i n).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [words,List.length_cons,ih]

theorem load_same {m n : Arm64.Memory} (area : Region) (valid : area.Valid) (off : Nat)
    (fits : off + 8 ≤ area.bytes) (same : ∀ p, area.Contains p → m.cells p = n.cells p) :
    m.read64 (area.base + BitVec.ofNat 64 off) = n.read64 (area.base + BitVec.ofNat 64 off) := by
  apply read64_eq_of_cells
  intro i
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact same _ (caller_region_contains_offset area valid _ (by have := i.isLt; omega))

theorem scalar_same {m n : Arm64.Memory} {a : Region} (v : a.Valid) (width : a.bytes = 32)
    (same : ∀ p, a.Contains p → m.cells p = n.cells p) : residue m a.base = residue n a.base := by
  have l := load_same a v 0 (by omega) same
  have u := load_same a v 8 (by omega) same
  have y := load_same a v 16 (by omega) same
  have z := load_same a v 24 (by omega) same
  have h : m.read64 a.base = n.read64 a.base := by simpa using l
  unfold residue readLimbs
  rw [h,u,y,z]

theorem words_same {m n : Arm64.Memory} {a : Region} (v : a.Valid) (i len : Nat)
    (fits : 32*(i+len) ≤ a.bytes)
    (same : ∀ j, i ≤ j → j < i+len → ∀ p, (slot a j).Contains p → m.cells p = n.cells p) :
    words a m i len = words a n i len := by
  induction len generalizing i with
  | zero => rfl
  | succ len ih =>
    rw [words,words,scalar_same (a := slot a i) (regionSlice_valid a _ _ v (by omega)) rfl
      (same i le_rfl (by omega)),ih _ (by omega) (fun j hj lt => same j (by omega) (by omega))]

structure Args where
  input : Address
  length : Address
  output : Address

structure Request where
  args : Args
  count : Nat

namespace Request

def read (m : Arm64.Memory) (a : Args) : Request := ⟨a,(m.read64 a.length).toNat⟩
def source (r : Request) : Region := ⟨r.args.input,32*r.count⟩
def dest (r : Request) : Region := ⟨r.args.output,32*r.count⟩
def size (r : Request) : Region := ⟨r.args.length,8⟩
def shared (r : Request) (p : Address) : Prop := r.source.Contains p ∨ r.size.Contains p
def inputs (r : Request) (m : Arm64.Memory) := words r.source m 0 r.count
def outputs (r : Request) (m : Arm64.Memory) := words r.dest m 0 r.count
def values (r : Request) (m : Arm64.Memory) := (r.inputs m).map decodeValue
def Canonical (r : Request) (m : Arm64.Memory) := ∀ x ∈ r.inputs m, x < modulus
def Aligned (r : Request) := r.args.input.toNat % 8 = 0 ∧ r.args.length.toNat % 8 = 0 ∧ r.args.output.toNat % 8 = 0

structure Valid (r : Request) : Prop where
  input : r.source.Valid
  length : r.size.Valid
  output : r.dest.Valid
  separate : ∀ p, r.shared p → ¬r.dest.Contains p

variable {r : Request} {m n : Arm64.Memory} {i j : Nat}

theorem Valid.small (v : r.Valid) : r.count < 2^64 := by
  have h : r.args.input.toNat + 32*r.count ≤ 2^64 := v.input
  omega

theorem Valid.src (v : r.Valid) (hi : i < r.count) : (slot r.source i).Valid :=
  regionSlice_valid _ _ _ v.input (by change 32*i+32 ≤ 32*r.count;omega)

theorem Valid.dst (v : r.Valid) (hi : i < r.count) : (slot r.dest i).Valid :=
  regionSlice_valid _ _ _ v.output (by change 32*i+32 ≤ 32*r.count;omega)

theorem Valid.reads (v : r.Valid) (hi : i < r.count) (p : Address) (h : (slot r.source i).Contains p) :
    r.shared p := .inl (regionSlice_inside _ _ _ v.input (by change 32*i+32 ≤ 32*r.count;omega) p h)

theorem Valid.writes (v : r.Valid) (hi : i < r.count) (p : Address) (h : (slot r.dest i).Contains p) :
    r.dest.Contains p := regionSlice_inside _ _ _ v.output (by change 32*i+32 ≤ 32*r.count;omega) p h

theorem Valid.order (v : r.Valid) (lt : i < j) (hj : j < r.count) :
    (slot r.dest i).Disjoint (slot r.dest j) :=
  regionSlices_disjoint _ _ _ _ _ v.output (by omega) (by change 32*j+32 ≤ 32*r.count;omega)

theorem Valid.same (v : r.Valid) (fixed : ∀ p, r.shared p → m.cells p = n.cells p) :
    r.inputs m = r.inputs n :=
  words_same v.input 0 r.count (by simp [source]) (fun _ _ lt p h => fixed p (v.reads (by simpa using lt) p h))

theorem values_length (r : Request) (m : Arm64.Memory) : (r.values m).length = r.count := by
  rw [values,List.length_map,inputs,words_length]

theorem Canonical.encoded (h : r.Canonical m) : (r.values m).map encodeValue = r.inputs m :=
  canonical_input _ h

end Request
end Crypto.Kzg.BatchInverse
