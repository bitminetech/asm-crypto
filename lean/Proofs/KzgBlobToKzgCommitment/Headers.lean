import Proofs.KzgBlobToKzgCommitment.Storage

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Crypto.Kzg.BlobToKzgCommitment
open Crypto.Baseline (Address)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta write64_cells_outside)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords writeWords_word)
open EthLib.Cryptography.Kzg (Blob TrustedSetup)

structure Prepared (b : Buffers) (m t : Arm64.Memory) : Prop where
  count : t.read64 b.length.base = 4096#64
  capacity : t.read64 b.arena.base = 168232#64
  poly : ∀ p, b.poly.Contains p → t.cells p = m.cells p

variable {b : Buffers} {m t v : Arm64.Memory}

theorem Prepared.keep (h : Prepared b m t) (valid : b.Ready)
    (same : ∀ p, b.scratch.Contains p → v.cells p = t.cells p) : Prepared b m v := by
  refine ⟨?_,?_,fun p hit => (same p (valid.poly_inside p hit)).trans (h.poly p hit)⟩
  · rw [← h.count]
    apply read64_eq_of_cells
    intro i
    exact same _ (valid.length_inside _ (caller_region_contains_offset _ valid.length_valid _ i.isLt))
  · rw [← h.capacity]
    apply read64_eq_of_cells
    intro i
    exact same _ (valid.arena_inside _ (caller_region_contains_offset _ valid.arena_valid _
      (Nat.lt_trans i.isLt (by change 8 < 168232;decide))))

theorem Prepared.inputs {st : TrustedSetup} {blob : Blob}
    (h : Prepared b m t) (valid : b.Ready) (source : Setup b st t) (data : Parsed b blob m) :
    b.combination.Inputs t := Crypto.Kzg.BlobToKzgCommitment.inputs source (data.keep valid h.poly) h.count h.capacity

def writeHeaders (b : Buffers) (m : Arm64.Memory) :=
  (m.write64 b.length.base 4096#64).write64 b.arena.base 168232#64

private theorem read_written (m : Arm64.Memory) (p w : Address) : (m.write64 p w).read64 p = w := by
  simpa only [writeWords,Nat.mul_zero,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using
    writeWords_word m p (fun _ => w) 1 0 (by decide) (by decide)

theorem outside_arena (valid : b.Ready) (m : Arm64.Memory) (p : Address)
    (off : ¬b.arena.Contains p) :
    (writeHeaders b m).cells p = (m.write64 b.length.base 4096#64).cells p := by
  refine write64_cells_outside _ _ _ _ ?_
  exact Nat.le_trans (by change 8 ≤ 168232;decide) (caller_outside_delta _ valid.arena_valid p off)

theorem writeHeaders_outside (valid : b.Ready) (m : Arm64.Memory) (p : Address)
    (len : ¬b.length.Contains p) (off : ¬b.arena.Contains p) :
    (writeHeaders b m).cells p = m.cells p :=
  (outside_arena valid m p off).trans
    (write64_cells_outside _ _ _ _ (caller_outside_delta _ valid.length_valid p len))

theorem initialized (valid : b.Ready) (m : Arm64.Memory) : Prepared b m (writeHeaders b m) := by
  refine ⟨?_,read_written _ _ _,?_⟩
  · refine Eq.trans ?_ (read_written m b.length.base 4096#64)
    apply read64_eq_of_cells
    intro i
    exact outside_arena valid m _ (fun hit => valid.length_arena _
      ⟨caller_region_contains_offset _ valid.length_valid _ i.isLt,hit⟩)
  · intro p hit
    exact writeHeaders_outside valid m p (fun x => valid.poly_length p ⟨hit,x⟩)
      (fun x => valid.poly_arena p ⟨hit,x⟩)

#print axioms initialized
end Crypto.Kzg.BlobToKzgCommitment
