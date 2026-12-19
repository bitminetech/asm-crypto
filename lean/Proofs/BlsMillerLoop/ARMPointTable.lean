import Proofs.BlsMillerLoop.ARMBounds
import Proofs.BlsMillerLoop.Pool

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsFpNeg (modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsMiller (Layout)
open BlsMiller.ARM64 (Context Bounds negPool oneRegion constantPool squaredPool squarePool Readable)
open Crypto.Kzg.FrMul (pack)

structure PointTable (b : Buffers) (k : Stack) (base : Word) (add : Bool)
    (m : Arm64.Memory) : Prop where
  regions : PointRegions b k base add
  oneArea : add = true → Protected b k (oneRegion (stepBase add base))
  one : add = true → (readWords m (oneRegion (stepBase add base)).base).value = 2^384 % BlsFpNeg.modulus
  neg : readWords m (negPool add (stepBase add base)).base = modulusWords
  modulus : readWords m (constantPool add (stepBase add base)).base = modulusWords
  inverse : m.read64 ((constantPool add (stepBase add base)).base + 48#64) =
    BitVec.ofNat 64 BlsFpMul.negInverse
  squared : pack (BlsFp2Mul.ARM64.readWords m (squaredPool add (stepBase add base)).base 12) =
    BlsFpNeg.modulus * BlsFpNeg.modulus
  squareModulus : ∀ op, readWords m (squarePool add (stepBase add base) op).base = modulusWords
  squareInverse : m.read64 ((squarePool add (stepBase add base) .multiply).base + 48#64) =
    BitVec.ofNat 64 BlsFpMul.negInverse

structure PointReads (base : Word) (add : Bool) (s : Arm64.State) : Prop where
  pool : Readable s.mem (constantPool add (stepBase add base))
  squared : Readable s.mem (squaredPool add (stepBase add base))
  square : ∀ op, Readable s.mem (squarePool add (stepBase add base) op)
  neg : Readable s.mem (negPool add (stepBase add base))
  one : add = true → Readable s.mem (oneRegion (stepBase add base))

variable {b : Buffers} {k : Stack} {base : Word} {add : Bool} {s : Arm64.State}
  {m : Arm64.Memory} {l : Layout} {i own : Nat}

theorem PointTable.context (h : PointTable b k base add m)
    (same : Preserves b k m s.mem) (rd : PointReads base add s)
    (placed : ∀ j, (programAt base j).CodeLoaded s.mem)
    (bounds : Bounds add (stepBase add base) l own)
    (mem : BlsMiller.MemoryGrants l own s.mem) (row : AtRow b i l)
    (inside : Within (l.stack own) k.full) : Context add (stepBase add base) l own s := by
  have p := h.regions
  refine ⟨bounds,fun j => placed (.point add j),mem,rd.pool,rd.squared,rd.square,rd.neg,rd.one,
    (p.pool.field (by decide : 48 ≤ 56) same).trans h.modulus,
    (p.pool.inv (Nat.le_refl 56) same).trans h.inverse,
    (congrArg pack (p.squared.wide rfl same)).trans h.squared,?_,
    ((p.square .multiply).inv (Nat.le_refl 56) same).trans h.squareInverse,
    (p.neg.field (Nat.le_refl 48) same).trans h.neg,
    fun e => (h.oneArea e).one rfl same (h.one e) row inside⟩
  intro op
  apply Eq.trans _ (h.squareModulus op)
  exact (p.square op).field (by cases op <;> first | exact Nat.le_refl 48 | exact (by decide : 48 ≤ 56)) same

#print axioms PointTable.context

end Crypto.BlsMillerLoop.ARM64
