import Proofs.BlsFpSqrt.RISCVSquareEntry
import Proofs.BlsFpPow.RISCVProductResult

namespace Crypto.BlsFpSqrt.RISCV64

set_option maxRecDepth 16000
set_option maxHeartbeats 4500000

open Crypto.Baseline (Region)
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (execute Replay loaded CodeGrants fragment_replay)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_read caller_region_write)
open Crypto.BlsFpMul.RISCV64 (Footprints leftRegion rightRegion resultRegion constantRegion readLimbs poolAddress)
open Crypto.Kzg.FrMul.RISCV64 (stackRegion savedStack savedMemory read_outside_stack)
open Crypto.BlsFpPow.RISCV64 (ReadSame)

def productStack (s : CPU) : Region := regionSlice (frame s) 928 80

theorem square_regions {base : Addr} {c : Invocation base} {s : CPU} (p : Powered c s) :
    let q := squareEntry base s
    stackRegion q = productStack c.cpu ∧ resultRegion q = squareArea c.cpu ∧
      leftRegion q = candidateArea c.cpu ∧ rightRegion q = candidateArea c.cpu ∧ constantRegion q = poolArea base := by
  have entry := square_entry p
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold stackRegion savedStack
    change Region.mk ((squareEntry base s).reg 2#5 - 80#64) 80 = productStack c.cpu
    rw [entry.stack]
    change Region.mk (c.cpu.reg 2#5 - 208#64 - 80#64) 80 =
      Region.mk (c.cpu.reg 2#5 - 1216#64 + 928#64) 80
    congr 1
    bv_omega
  · unfold resultRegion
    change Region.mk ((squareEntry base s).reg 10#5) 48 = _
    rw [entry.result]
    rfl
  · unfold leftRegion
    change Region.mk ((squareEntry base s).reg 11#5) 48 = _
    rw [entry.left]
    rfl
  · unfold rightRegion
    change Region.mk ((squareEntry base s).reg 12#5) 48 = _
    rw [entry.right]
    rfl
  · unfold constantRegion poolAddress
    rw [entry.pc]
    rfl

theorem footprints {base : Addr} {c : Invocation base} {s : CPU} (p : Powered c s) :
    Footprints (squareEntry base s) := by
  obtain ⟨scratch, target, left, right, constants⟩ := square_regions p
  have work := regionSlice_valid (frame c.cpu) 928 80 c.frame_valid (by change 928 + 80 ≤ 1216; decide)
  have result := regionSlice_valid (frame c.cpu) 1056 48 c.frame_valid (by change 1056 + 48 ≤ 1216; decide)
  have input := regionSlice_valid (frame c.cpu) 1008 48 c.frame_valid (by change 1008 + 48 ≤ 1216; decide)
  have workResult : (productStack c.cpu).Disjoint (squareArea c.cpu) :=
    regionSlices_disjoint _ _ _ _ _ c.frame_valid (by decide) (by change 1056 + 48 ≤ 1216; decide)
  have workInput : (productStack c.cpu).Disjoint (candidateArea c.cpu) :=
    regionSlices_disjoint _ _ _ _ _ c.frame_valid (by decide) (by change 1008 + 48 ≤ 1216; decide)
  have resultInput : (squareArea c.cpu).Disjoint (candidateArea c.cpu) :=
    fun x h => regionSlices_disjoint (frame c.cpu) 1008 48 1056 48 c.frame_valid
      (by decide) (by change 1056 + 48 ≤ 1216; decide) x ⟨h.2, h.1⟩
  have apart : (productStack c.cpu).Disjoint (poolArea base) := by
    intro x h
    have inside := regionSlice_inside _ _ _ c.frame_valid (by change 928 + 80 ≤ 1216; decide) x h.1
    exact c.separated x (.inr inside) (.inr (.inr (.inr (.inl h.2))))
  exact ⟨scratch ▸ work, target ▸ result, left ▸ input, right ▸ input, constants ▸ c.pool.extent,
    scratch ▸ target ▸ workResult, scratch ▸ left ▸ workInput, scratch ▸ right ▸ workInput,
    scratch ▸ constants ▸ apart, .inr (target ▸ left ▸ resultInput), .inr (target ▸ right ▸ resultInput)⟩

theorem square_inputs {base : Addr} {c : Invocation base} {s : CPU} (p : Powered c s) :
    Crypto.BlsFpMul.RISCV64.Inputs (squareEntry base s) := by
  let q := squareEntry base s
  have shape := footprints p
  have ⟨scratch, target, left, right, constants⟩ := square_regions p
  have frameSame : ReadSame s.mem c.cpu.mem (poolArea base) :=
    fun x h => p.frame x (fun owns => c.separated x (.inr owns) (.inr (.inr (.inr (.inl h)))))
  have poolEq := frameSame.limbs c.pool.extent (by change 48 ≤ 56; decide)
  have invEq := frameSame.word c.pool.extent 48 (by change 48 + 8 ≤ 56; decide)
  have bound : (readLimbs q.mem (rightRegion q).base).value < Crypto.BlsFpNeg.modulus := by
    rw [(square_entry p).mem, right, p.value]
    exact fromFp_canonical _
  have table := Crypto.BlsFpMul.RISCV64.load_limbs_outside q shape.stack (constantRegion q) shape.constants
    shape.constantsSeparate (by change 48 ≤ 56; decide)
  have rhs := Crypto.BlsFpMul.RISCV64.load_limbs_outside q shape.stack (rightRegion q) shape.right
    shape.rightSeparate (by change 48 ≤ 48; decide)
  have negInv := read_outside_stack q shape.stack (constantRegion q) shape.constants shape.constantsSeparate 48
    (by change 48 + 8 ≤ 56; decide)
  refine ⟨?_, ?_, rhs.symm ▸ bound⟩
  · exact table.trans (by
      rw [(square_entry p).mem, constants, poolEq]
      exact c.poolMatch)
  · exact negInv.trans (by
      rw [(square_entry p).mem, constants, invEq]
      exact c.inverseMatch)

theorem read_grant (m : Arm64.Memory) (r : Region) (valid : r.Valid)
    (aligned : r.base.toNat % 8 = 0) (allows : ∀ p, r.Contains p → m.canRead p 1 = true)
    (off : Nat) (multiple : off % 8 = 0) (fits : off + 8 ≤ r.bytes) :
    (Access.read (r.base + BitVec.ofNat 64 off) .double).permitted m = true := by
  simp only [Access.permitted, Crypto.RISCV64.Width.bytes, Bool.and_eq_true, beq_iff_eq]
  refine ⟨?_, caller_region_read _ _ valid allows _ _ fits⟩
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem write_grant (m : Arm64.Memory) (r : Region) (valid : r.Valid)
    (aligned : r.base.toNat % 8 = 0) (allows : ∀ p, r.Contains p → m.canWrite p 1 = true)
    (off : Nat) (multiple : off % 8 = 0) (fits : off + 8 ≤ r.bytes) :
    (Access.write (r.base + BitVec.ofNat 64 off) .double).permitted m = true := by
  simp only [Access.permitted, Crypto.RISCV64.Width.bytes, Bool.and_eq_true, beq_iff_eq]
  refine ⟨?_, caller_region_write _ _ valid allows _ _ fits⟩
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem square_data {base : Addr} {c : Invocation base} {s : CPU} (p : Powered c s) :
    Crypto.BlsFpMul.RISCV64.CallGrants (squareEntry base s) := by
  let q := squareEntry base s
  have entry := square_entry p
  have shape := footprints p
  have ⟨scratch, target, left, right, constants⟩ := square_regions p
  have alignment (k : Nat) (a : k % 8 = 0) : ((frame c.cpu).base + BitVec.ofNat 64 k).toNat % 8 = 0 := by
    have sp := c.stackAligned
    have fits := c.stackAvailable
    change (c.cpu.reg 2#5 - 1216#64 + BitVec.ofNat 64 k).toNat % 8 = 0
    rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    change (((2 ^ 64 - 1216 + (c.cpu.reg 2#5).toNat) % 2 ^ 64 + k % 2 ^ 64) % 2 ^ 64) % 8 = 0
    omega
  have readable (k size : Nat) (valid : k + size ≤ 1216)
      (x : Addr) (inside : (regionSlice (frame c.cpu) k size).Contains x) : q.mem.canRead x 1 = true := by
    rw [entry.mem]
    exact p.read _ _ (c.stackRead x (regionSlice_inside _ _ _ c.frame_valid valid x inside))
  have writable (k size : Nat) (valid : k + size ≤ 1216)
      (x : Addr) (inside : (regionSlice (frame c.cpu) k size).Contains x) : q.mem.canWrite x 1 = true := by
    rw [entry.mem]
    simp only [Arm64.Memory.canWrite, Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm p.permission]
    exact c.stackWrite x (regionSlice_inside _ _ _ c.frame_valid valid x inside)
  have leftRead := read_grant q.mem (candidateArea c.cpu)
    (left ▸ shape.left) (alignment 1008 (by decide)) (readable 1008 48 (by decide))
  have outputWrite := write_grant q.mem (squareArea c.cpu)
    (target ▸ shape.result) (alignment 1056 (by decide)) (writable 1056 48 (by decide))
  have stackRead := read_grant q.mem (productStack c.cpu)
    (scratch ▸ shape.stack) (alignment 928 (by decide)) (readable 928 80 (by decide))
  have stackWrite := write_grant q.mem (productStack c.cpu)
    (scratch ▸ shape.stack) (alignment 928 (by decide)) (writable 928 80 (by decide))
  have poolRead := read_grant q.mem (poolArea base) c.pool.extent c.pool.aligned
    (fun qx h => by rw [entry.mem]; exact p.read qx 1 (c.poolRead qx h))
  constructor
  · exact fun j hj fit => entry.left ▸ leftRead j hj fit
  · exact fun j hj fit => entry.right ▸ leftRead j hj fit
  · intro j hj fit
    have addr : poolAddress (squareEntry base s) = (poolArea base).base := by
      unfold poolAddress
      rw [entry.pc]
      rfl
    rw [addr]
    exact poolRead j hj fit
  · exact fun j hj fit => entry.result ▸ outputWrite j hj fit
  · intro j hj fit
    have stack := congrArg Region.base scratch
    change savedStack q = _ at stack
    rw [stack]
    exact stackRead j hj (by change j + 8 ≤ 80; omega)
  · intro j hj fit
    have stack := congrArg Region.base scratch
    change savedStack q = _ at stack
    rw [stack]
    exact stackWrite j hj (by change j + 8 ≤ 80; omega)

end Crypto.BlsFpSqrt.RISCV64
