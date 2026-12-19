import Proofs.BlsMillerLoop.RISCVBounds
import Proofs.BlsMillerLoop.Pool
import Proofs.BlsMillerLoop.RISCVPath
import Proofs.BlsMiller.RISCVView

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsFpNeg (modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsMiller (Layout)
open BlsMiller.RISCV64 (Resources Bounds negPool oneRegion arithmeticPool ReadWindow)

structure PointTable (b : Buffers) (k : Stack) (start : Crypto.RISCV64.CPU) (add : Bool)
    (m : Arm64.Memory) : Prop where
  regions : PointRegions b k start add
  oneArea : add = true → Protected b k (oneRegion (anchor start (stepBase add start.pc)))
  one : add = true → (readWords m (oneRegion (anchor start (stepBase add start.pc))).base).value = 2^384 % BlsFpNeg.modulus
  neg : readWords m (negPool add (anchor start (stepBase add start.pc))).base = modulusWords
  arithmetic : ∀ op, readWords m (arithmeticPool add (anchor start (stepBase add start.pc)) op).base = modulusWords
  inverse : m.read64 ((arithmeticPool add (anchor start (stepBase add start.pc)) .multiply).base + 48#64) =
    BitVec.ofNat 64 BlsFpMul.negInverse

structure PointReads (start : Crypto.RISCV64.CPU) (add : Bool) (s : Crypto.RISCV64.CPU) : Prop where
  pool : ∀ op, ReadWindow (arithmeticPool add (anchor start (stepBase add start.pc)) op) s.mem
  neg : ReadWindow (negPool add (anchor start (stepBase add start.pc))) s.mem
  one : add = true → ReadWindow (oneRegion (anchor start (stepBase add start.pc))) s.mem

variable {b : Buffers} {k : Stack} {start s : Crypto.RISCV64.CPU} {add : Bool}
  {m : Arm64.Memory} {l : Layout} {i own : Nat}

theorem PointTable.resources (h : PointTable b k start add m)
    (pc : s.pc = stepBase add start.pc) (same : Preserves b k m s.mem)
    (rd : PointReads start add s) (placed : Mapped start s)
    (bounds : Bounds add s l own) (mem : BlsMiller.MemoryGrants l own s.mem) (row : AtRow b i l)
    (inside : Within (l.stack own) k.full) : Resources add s l own := by
  refine ⟨bounds,placed.point pc,mem,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    cases start
    cases s
    simp only at pc
    subst_vars
  · exact rd.pool
  · intro op
    apply Eq.trans _ (h.arithmetic op)
    apply (h.regions.arithmetic op).field _ same
    cases op <;> first | exact Nat.le_refl 48 | exact (by decide : 48 ≤ 56)
  · exact ((h.regions.arithmetic .multiply).inv (Nat.le_refl 56) same).trans h.inverse
  · exact rd.neg
  · exact (h.regions.neg.field (Nat.le_refl 48) same).trans h.neg
  · exact fun e => (h.oneArea e).one rfl same (h.one e) row inside
  · exact rd.one

#print axioms PointTable.resources

end Crypto.BlsMillerLoop.RISCV64
