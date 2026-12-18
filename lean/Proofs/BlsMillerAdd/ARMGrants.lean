import Proofs.BlsMillerAdd.ARMStage
import Proofs.BlsMillerAdd.Constant
import Proofs.BlsMillerAdd.ARMBounds

set_option autoImplicit false
set_option maxRecDepth 17000
set_option maxHeartbeats 3800000

namespace Crypto.BlsMillerAdd.ARM64

open Crypto.BlsMiller (Layout MemoryGrants word_reads word_writes Allows)
open Crypto.Poly1305 (Word)
open Crypto.BlsFp12Conjugate (prefix_subset copiedRegion copyWords)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead writeWords_canWrite)
open Arm64 (State)

variable {l : Layout} {own : Nat} {s : State} {base : Word}

private theorem work (g : MemoryGrants l own s.mem)
    (offset : Nat) (n : Nat) (fits : offset + 8*n ≤ 672) (i : Fin n) :
    s.mem.canWrite (l.work + BitVec.ofNat 64 offset + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have bound : 672 ≤ (l.bank .work).bytes := by cases k : l.addition <;> simp [Layout.bank,k]
  exact Crypto.ARM64.Imported.caller_region_write _ _ (g.space.valid.valid .work)
    (fun a h => g.writes a (g.space.owned_bank (b := .work) (by decide) a h))
    (offset + 8 * i.val) 8 (by omega)

theorem stage_rights (g : MemoryGrants l own s.mem) (add : l.addition = true)
    (p : Pointers l s) (pc : s.pc = base + 252#64)
    (table : Constant l own s.mem (constant base))
    (readable : Allows (fun a => s.mem.canRead a 1 = true) (copiedRegion (constant base) 6)) :
    StageRights l s base := by
  have q : copiedRegion l.q 24 = l.bank .affine := by simp [copiedRegion,Layout.bank,add]
  have reads : ∀ i : Fin 24, s.mem.canRead (l.q + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    apply word_reads (m := s.mem) (n := 24) (q_regions g.space.valid add).1 _ (by change 192 ≤ 192; decide)
    rw [q]
    exact fun a h => g.reads a (.inl (.inr h))
  have writes : ∀ i : Fin 24, s.mem.canWrite (l.work + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      work g 0 24 (by decide)
  obtain ⟨m1,r1,k1,_⟩ := q_effect g.space.valid add p reads writes
  have fillOK : FillRights l (afterQ s) base := by
    refine ⟨table.after_q g.space add m1, ?_, ?_, ?_⟩
    · intro i
      rw [m1, copyWords]
      exact writeWords_canRead _ _ _ _ _ _ (word_reads (m := s.mem) (n := 6) table.valid
        readable (by change 48 ≤ 48; decide) i)
    · intro i
      rw [m1,copyWords,writeWords_canWrite]
      exact work g 192 6 (by decide) i
    · intro i
      rw [m1,copyWords,writeWords_canWrite]
      exact work g 240 6 (by decide) i
  have m2 := (filled_memory r1 (by rw [k1,pc,BitVec.add_assoc]; rfl) fillOK).1
  refine ⟨reads,writes,fillOK,?_,?_⟩
  · intro i
    rw [m2,m1,fill,copyWords,copyWords]
    apply writeWords_canRead
    apply writeWords_canRead
    apply writeWords_canRead
    exact word_reads (m := s.mem) (n := 36) (g.space.valid.valid .state)
      (fun a h => g.reads a (.inr (.inl h))) (by change 8 * 36 ≤ 288; decide) i
  · intro i
    rw [m2,m1,fill,copyWords,copyWords,writeWords_canWrite,writeWords_canWrite,writeWords_canWrite]
    exact work g 288 36 (by decide) i

#print axioms stage_rights

end Crypto.BlsMillerAdd.ARM64
