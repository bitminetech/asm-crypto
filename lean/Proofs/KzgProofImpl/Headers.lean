import Proofs.KzgProofImpl.Nested
import Proofs.KzgProofImpl.Complete
import Proofs.KzgProofImpl.Frozen
import Proofs.KzgEvaluate.Layout
import Proofs.KzgQuotientInDomain.Layout

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
namespace Crypto.Kzg.ProofImpl
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack Scratch slot residue words words_same)
open Crypto.Kzg.QuotientInDomain (Holds)
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta write64_cells_outside)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords writeWords_word)
open EthLib.Cryptography.Bls (Fr)
open EthLib.Cryptography.Kzg (TrustedSetup)

variable {r : Request} {f g : Stack} {m n k u : Arm64.Memory} {p : Address} {i : Nat}

def reserve (r : Request) (m : Arm64.Memory) := m.write64 r.space.base 393216#64
def mark (r : Request) (m : Arm64.Memory) := (m.write64 r.length.base 4096#64).write64 r.arena.base 168232#64

theorem read_written (m : Arm64.Memory) (p w : Address) : (m.write64 p w).read64 p = w := by
  simpa only [writeWords,Nat.mul_zero,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using
    writeWords_word m p (fun _ => w) 1 0 (by decide) (by decide)

theorem reserve_frame (ok : r.Valid) (m : Arm64.Memory) :
    ReturnFrame r f m (reserve r m) r.space.Contains := by
  refine ⟨fun q _ off => write64_cells_outside _ _ _ _ ?_⟩
  exact Nat.le_trans (by change 8 ≤ 393216;decide) (caller_outside_delta _ ok.space q off)

theorem keep_capacity (l : Layout r f) (stable : BatchInverse.Outside f.callee (reserve r m) n) :
    n.read64 r.space.base = 393216#64 := by
  refine Eq.trans ?_ (read_written m r.space.base 393216#64)
  apply read64_eq_of_cells
  intro j
  have pin := caller_region_contains_offset _ l.valid.space j.val
    (by change j.val < 393216; have := j.isLt; omega)
  exact stable _ (mt (l.child _) (l.apart _ (.inr (.inl (l.valid.space_inside _ pin)))))

theorem mark_arena (ok : r.Valid) (m : Arm64.Memory) (off : ¬r.arena.Contains p) :
    (mark r m).cells p = (m.write64 r.length.base 4096#64).cells p := by
  refine write64_cells_outside _ _ _ _ ?_
  exact Nat.le_trans (by change 8 ≤ 168232;decide) (caller_outside_delta _ ok.arena p off)

theorem mark_count (ok : r.Valid) (m : Arm64.Memory) :
    (mark r m).read64 r.length.base = 4096#64 := by
  refine Eq.trans ?_ (read_written m r.length.base 4096#64)
  apply read64_eq_of_cells
  intro j
  exact mark_arena ok m (fun hit => ok.length_arena _ ⟨caller_region_contains_offset _ ok.length _ j.isLt,hit⟩)

theorem mark_frame (ok : r.Valid) (m : Arm64.Memory) :
    ReturnFrame r f m (mark r m) (fun q => r.length.Contains q ∨ r.arena.Contains q) :=
  ⟨fun q _ off => (mark_arena ok m (fun h => off (.inr h))).trans
    (write64_cells_outside _ _ _ _ (caller_outside_delta _ ok.length q (fun h => off (.inl h))))⟩

theorem ReturnFrame.space (h : ReturnFrame r f m n r.space.Contains) (l : Layout r f) :
    Stable r m n :=
  ⟨h.shared l (fun q x => .inl (l.valid.space_inside q x)),
   fun p hp => h.outside p (mt (l.child p) (l.apart p (.inr (.inr (.inr hp)))))
      (fun x => l.valid.scratchValue p ⟨l.valid.space_inside p x,hp⟩)⟩

theorem ReturnFrame.root (h : ReturnFrame r f m n r.space.Contains) (l : Layout r f)
    (hi : i < 4096) : residue n (r.hit i).z = residue m (r.hit i).z := by
  apply BatchInverse.scalar_same (l.valid.hit hi).z rfl
  intro p hp
  have hit := slot_part hi l.valid.roots rfl p hp
  exact h.outside p (mt (l.child p) (l.apart p (.inr (.inl (l.valid.roots_inside p hit)))))
    (fun x => l.valid.roots_space p ⟨hit,x⟩)

theorem ReturnFrame.args (h : ReturnFrame r f m n r.space.Contains) (l : Layout r f)
    (hi : i < 4096) (c : (r.hit i).Canonical m) :
    (r.hit i).Canonical n ∧ (r.hit i).answer n = (r.hit i).answer m := by
  have point := h.root l hi
  have stable := h.space l
  have val : residue n (r.hit i).y = residue m (r.hit i).y := stable.value.residue_eq l.valid.value rfl
  have inp : (r.hit i).inputs n = (r.hit i).inputs m := stable.shared.inputs l.valid
  refine ⟨⟨point.symm ▸ c.z,val.symm ▸ c.y,?_⟩,?_⟩
  · rw [inp];exact c.poly
  · rw [QuotientInDomain.Request.answer,point,inp,val];rfl

theorem marked {st : TrustedSetup} (l : Layout r f) (h : ReadyLinear r st m n)
    (stable : BatchInverse.Outside f.callee (mark r n) k) :
    r.combination.Inputs k := by
  have keep : ReturnFrame r f n k (fun q => r.length.Contains q ∨ r.arena.Contains q) :=
    ⟨fun q hf hd => (stable q hf).trans ((mark_frame (f := f) l.valid n).outside q hf hd)⟩
  have sub : ∀ q, r.length.Contains q ∨ r.arena.Contains q → r.scratch.Contains q :=
    fun q x => x.elim (l.valid.length_inside q) (l.valid.arena_inside q)
  have val : Holds r.value n k := fun p hp =>
    keep.outside p (mt (l.child p) (l.apart p (.inr (.inr (.inr hp)))))
      (fun x => l.valid.scratchValue p ⟨sub p x,hp⟩)
  have coeff : Holds r.quotient n k := fun p hp =>
    keep.outside p (mt (l.child p) (l.apart p (.inr (.inl (l.valid.quotient_inside p hp)))))
      (fun x => x.elim (fun a => l.valid.quotient_length p ⟨hp,a⟩) (fun a => l.valid.quotient_arena p ⟨hp,a⟩))
  have ready := h.move l.valid ⟨keep.shared l (fun q a => .inl (sub q a)),val⟩ coeff
  have scratch : Holds r.scratch (mark r n) k :=
    fun p hp => stable p (mt (l.child p) (l.apart p (.inr (.inl hp))))
  refine ready.inputs (Eq.trans ?_ (mark_count l.valid n)) (Eq.trans ?_ (read_written (n.write64 r.length.base 4096#64) r.arena.base 168232#64))
  · apply read64_eq_of_cells
    exact fun j => scratch _ (l.valid.length_inside _ (caller_region_contains_offset _ l.valid.length _ j.isLt))
  · apply read64_eq_of_cells
    intro j
    exact scratch _ (l.valid.arena_inside _ (caller_region_contains_offset _ l.valid.arena j.val
      (by change j.val < 168232; have := j.isLt;omega)))

#print axioms marked
#print axioms ReturnFrame.args

end Crypto.Kzg.ProofImpl
