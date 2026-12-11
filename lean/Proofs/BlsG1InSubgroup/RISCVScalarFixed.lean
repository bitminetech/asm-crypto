import Proofs.BlsG1InSubgroup.RISCVScalarResources
import Proofs.BlsG1InSubgroup.RISCVFieldValues

namespace Crypto.BlsG1InSubgroup.RISCV64

open Crypto.Baseline (Region)
open Crypto.RISCV64 (Addr CPU Access)
open Crypto.RISCV64.Linked (Loaded)
open Crypto.BlsG1Mul.Standard.RISCV64
  (Image ImageGrants imagesAt images_public EntryLiteral entryLiteral codeBytes)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.ARM64.Imported (caller_region_contains_offset canRead_cells_eq canExec_cells_eq)
open Crypto.Keccak256 (byteLength CodeLoaded)
open Crypto.P256.PointLoad.ARM64 (Readable)

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

def RegionCells (r : Region) (s t : CPU) : Prop :=
  ∀ a, r.Contains a → t.mem.cells a = s.mem.cells a

theorem RegionCells.offset {r : Region} {s t : CPU}
    (cells : RegionCells r s t) (valid : r.Valid) {off : Nat} (fits : off < r.bytes) :
    t.mem.cells (r.base + BitVec.ofNat 64 off) = s.mem.cells (r.base + BitVec.ofNat 64 off) :=
  cells _ (caller_region_contains_offset r valid off fits)

theorem RegionCells.readable {r : Region} {s t : CPU}
    (cells : RegionCells r s t) (read : Readable s.mem r) : Readable t.mem r := by
  refine ⟨read.valid, fun a held => ?_⟩
  rw [canRead_cells_eq t.mem s.mem a 1 (by
    intro i hi
    have zero : i = 0 := by omega
    simpa [zero] using cells a held)]
  exact read.read a held

theorem RegionCells.window {r : Region} {s t : CPU}
    (cells : RegionCells r s t) (valid : r.Valid) (read : Crypto.BlsG1Double.RISCV64.ReadWindow r s.mem) :
    Crypto.BlsG1Double.RISCV64.ReadWindow r t.mem := by
  intro off aligned fits
  have old := read off aligned fits
  simp only [Access.permitted, Bool.and_eq_true] at old ⊢
  refine ⟨old.1,?_⟩
  change t.mem.canRead (r.base + BitVec.ofNat 64 off) 8 = true
  rw [canRead_cells_eq t.mem s.mem (r.base + BitVec.ofNat 64 off) 8 (by
    intro j hj
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact cells.offset valid (by change off + 8 ≤ r.bytes at fits; omega))]
  exact old.2

theorem RegionCells.limbs {r : Region} {s t : CPU}
    (cells : RegionCells r s t) (valid : r.Valid) (fits : 48 ≤ r.bytes) :
    readWords t.mem r.base = readWords s.mem r.base :=
  read_limbs_preserved (fun j bound => cells.offset valid (by omega))

theorem RegionCells.word {r : Region} {s t : CPU}
    (cells : RegionCells r s t) (valid : r.Valid) (off : Nat) (fits : off + 8 ≤ r.bytes) :
    t.mem.read64 (r.base + BitVec.ofNat 64 off) = s.mem.read64 (r.base + BitVec.ofNat 64 off) := by
  apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
  intro j
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact cells.offset valid (by have := j.isLt; omega)

theorem fixed_loaded {s t : CPU} (pc : t.pc = s.pc)
    (same : ∀ a, codeBytes s a → t.mem.cells a = s.mem.cells a)
    (loaded : Loaded (imagesAt s) s.mem) (grants : ImageGrants s s) :
    Loaded (imagesAt t) t.mem ∧ ImageGrants t t := by
  have image := images_public t s pc
  refine ⟨?_,?_⟩
  · rw [image]
    constructor
    · intro r
      have old := loaded.bytes r
      intro j hj
      exact (congrArg UInt8.ofBitVec (Crypto.ARM64.Imported.read8_of_cell _
        (same _ ⟨r,j,by omega,rfl⟩))).trans (old j hj)
    · intro r j hj
      have eq := same _ ⟨r,j,by omega,rfl⟩
      simpa only [Arm64.Memory.perm, eq] using loaded.readOnly r j hj
  · refine ⟨?_,?_⟩
    · intro r
      rw [image,canExec_cells_eq t.mem s.mem _ _ (fun j hj => same _ ⟨r,j,hj,rfl⟩)]
      exact grants.executable r
    · intro r
      rw [image]
      exact grants.even r

theorem fixed_infinity {s t : CPU} (pc : t.pc = s.pc)
    (sp : t.reg 2#5 = s.reg 2#5)
    (cells : RegionCells (entryLiteral s) s t) (old : EntryLiteral s) :
    EntryLiteral t := by
  have literal : entryLiteral t = entryLiteral s := by simp [entryLiteral,pc]
  have stack : Crypto.BlsG1Mul.Standard.RISCV64.entryStack t = Crypto.BlsG1Mul.Standard.RISCV64.entryStack s := by
    simp [Crypto.BlsG1Mul.Standard.RISCV64.entryStack,sp]
  refine ⟨literal.symm ▸ cells.readable old.readable,literal.symm ▸ old.aligned,
    stack.symm ▸ literal.symm ▸ old.apart,?_⟩
  rw [literal]
  intro j
  rw [← old.loaded j]
  exact Crypto.ARM64.Imported.read8_of_cell _ (cells.offset old.readable.valid j.isLt)

#print axioms fixed_loaded
#print axioms fixed_infinity

end Crypto.BlsG1InSubgroup.RISCV64
