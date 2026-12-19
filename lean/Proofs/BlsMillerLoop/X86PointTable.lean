import Proofs.BlsMillerLoop.X86Bounds
import Proofs.BlsMillerLoop.Pool
import Proofs.BlsMillerLoop.X86Replay

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsFpNeg (modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsMiller (Layout)
open BlsMiller.X86_64 (Context Bounds negPool oneRegion arithmeticPool ByteGrants pool_width)
open Crypto.Baseline (Authority)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.BlsG2Add.X86_64 (CanRead)
open Crypto.BlsG2Double.X86_64 (FeatureProfile)

variable [FeatureProfile]

structure PointTable (b : Buffers) (k : Stack) (start : X86.Cpu) (add : Bool)
    (m : Arm64.Memory) : Prop where
  regions : PointRegions b k start add
  oneArea : add = true → Protected b k (oneRegion (anchor start (stepBase add start.rip)))
  one : add = true → (readWords m (oneRegion (anchor start (stepBase add start.rip))).base).value = 2^384 % BlsFpNeg.modulus
  neg : readWords m (negPool add (anchor start (stepBase add start.rip))).base = modulusWords
  arithmetic : ∀ op, readWords m (arithmeticPool add (anchor start (stepBase add start.rip)) op).base = modulusWords
  inverse : m.read64 ((arithmeticPool add (anchor start (stepBase add start.rip)) .multiply).base + 48#64) =
    BitVec.ofNat 64 BlsFpMul.negInverse
  aligned : (arithmeticPool add (anchor start (stepBase add start.rip)) .multiply).base.toNat % 8 = 0

structure PointReads (start : X86.Cpu) (add : Bool) (a : Authority) : Prop where
  pool : ∀ op, CanRead (arithmeticPool add (anchor start (stepBase add start.rip)) op) a
  neg : CanRead (negPool add (anchor start (stepBase add start.rip))) a
  one : add = true → CanRead (oneRegion (anchor start (stepBase add start.rip))) a

variable {b : Buffers} {k : Stack} {start s : X86.Cpu} {add : Bool} {a : Authority}
  {m : Arm64.Memory} {l : Layout} {i own : Nat}

theorem PointTable.context (h : PointTable b k start add m)
    (pc : s.rip = stepBase add start.rip) (same : Preserves b k m (byteView s.mem))
    (rd : PointReads start add a) (placed : Placed start s a)
    (bounds : Bounds add s l own) (mem : ByteGrants l own a) (row : AtRow b i l)
    (inside : Within (l.stack own) k.full) : Context add s a l own s := by
  refine ⟨bounds,?_,?_,mem,?_,?_,?_,?_,?_,?_,?_⟩
  · intro j
    rw [point_address pc,point_bytes start s j]
    exact placed.image _
  · intro j
    rw [point_address pc,point_bytes start s j]
    exact placed.execute _
  all_goals
    cases start
    cases s
    simp only at pc
    subst_vars
  · exact rd.pool
  · intro op
    apply Eq.trans _ (h.arithmetic op)
    apply (h.regions.arithmetic op).field _ same
    cases op with
    | add | subtract => exact Nat.le_refl 48
    | multiply => rw [pool_width]; decide
  · rw [byteView_read64]
    exact ((h.regions.arithmetic .multiply).inv (by rw [pool_width]) same).trans h.inverse
  · exact rd.neg
  · exact (h.regions.neg.field (Nat.le_refl 48) same).trans h.neg
  · exact fun e => (h.oneArea e).one rfl same (h.one e) row inside
  · exact rd.one

#print axioms PointTable.context

end Crypto.BlsMillerLoop.X86_64
