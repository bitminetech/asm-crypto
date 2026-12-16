import Proofs.KzgEvaluate.Preserved

set_option autoImplicit false
namespace Crypto.Kzg.Evaluate
open Crypto.Kzg.QuotientInDomain (Generated Holds domain)
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchInverse (Stack Outside residue stored_zero)
open Crypto.HMACSHA256 (regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.KzgBitReversal (address_in_arena)
open EthLib.Cryptography.Bls (Fr)

structure Reset (r : Request) (f : Stack) (m n : Arm64.Memory) : Prop where
  stable : Preserved r f m n
  keep : ∀ p, r.shared p ∨ r.scratch.Contains p → n.cells p = m.cells p
  zero : residue n r.result = 0

variable {r : Request} {f : Stack} {m n k old start : Arm64.Memory} {p : Address}

theorem Reset.make (l : Layout r f) (h : Preserved r f (writeWords m r.result (fun _ => 0) 4) n)
    (same : Outside f.area (writeWords m r.result (fun _ => 0) 4) n) :
    Reset r f m n := by
  have a := stored_zero m r.dest l.valid.result rfl
  refine ⟨(Preserved.result l a.frame).trans h,?_,?_⟩
  · intro q hq
    rcases hq with hs | hw
    · exact (same _ (l.apart q (.inl hs))).trans
        (a.frame _ (fun hd => l.valid.fixed q hs (.inr hd)))
    · exact (same _ (l.apart q (.inr (.inl hw)))).trans
        (a.frame _ (fun hd => l.valid.apart q ⟨hw,hd⟩))
  · exact (same.other l.valid.result rfl (fun q hit => l.apart q (.inr (.inr hit.2)) hit.1)).trans
      (a.result.trans BatchInverse.encode_zero)

theorem Generated.keep (h : Generated r.roots m) (v : r.Valid)
    (eq : Holds r.roots m n) : Generated r.roots n := by
  intro i j
  have cell := eq _ (address_in_arena (base := r.roots.base) (bits := 12) (stride := 32) v.roots i j)
  simpa only [Arm64.Memory.read8,cell] using h i j

theorem Reset.ready (l : Layout r f) (original : r.Canonical old)
    (shared : ∀ q, r.shared q → start.cells q = old.cells q)
    (generated : Generated r.roots start)
    (built : Filled r (r.atZ old) start m 0 domain)
    (answer : (batchCall r p).outputs k = BatchInverse.reference ((batchCall r p).inputs m))
    (mem : ∀ q, ¬f.callee.Contains q → ¬r.reciprocals.Contains q → k.cells q = m.cells q)
    (empty : Reset r f k n) :
    Generated r.roots n ∧ Accumulator r (r.atZ old) Fr.zero n 0 domain (r.polynomial old)
      (inverses (r.atZ old) domain) := by
  have apart : r.roots.Disjoint r.reciprocals :=
    regionSlices_disjoint _ _ _ _ _ l.valid.work (by decide) (by change 262144+131072 ≤ 393216;decide)
  have gen : Generated r.roots n := by
    apply Generated.keep (r := r) generated l.valid
    intro q hq
    have hs := l.valid.rootPart q hq
    exact (empty.keep q (.inr hs)).trans ((mem q (mt (l.child q) (l.apart q (.inr (.inl hs))))
      (fun h => apart q ⟨hq,h⟩)).trans (built.roots q hq))
  refine ⟨gen,batch_result original l.valid built answer ?_ gen ?_ empty.zero⟩
  · exact fun q hq => empty.keep q (.inr (l.valid.inversePart q hq))
  · intro q hq
    exact (empty.keep q (.inl hq)).trans ((mem q (mt (l.child q) (l.apart q (.inl hq)))
      (fun h => l.valid.fixed q hq (.inl (l.valid.inversePart q h)))).trans
        ((built.shared q hq).trans (shared q hq)))

end Crypto.Kzg.Evaluate
