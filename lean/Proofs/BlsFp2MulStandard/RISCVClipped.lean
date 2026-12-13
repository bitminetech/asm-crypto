import Proofs.BlsFp2MulStandard.RISCVTrace
import Proofs.BlsFp6Mul.RISCVViewReplay

namespace Crypto.BlsFp2MulStandard.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Access Addr CPU Memory)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem step_view restore_replay restrictMem restricted_read8
  restricted_read64 restricted_exec restricted_scope restricted_read restricted_write)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFpSub.RISCV64 (readLimbs)
open Crypto.Keccak256 (byteLength)

private theorem window {region : Region} (valid : region.Valid) {off : Nat}
    (fits : off + 8 ≤ region.bytes) {i : Nat} (hi : i < 8) :
    region.Contains (region.base + BitVec.ofNat 64 off + BitVec.ofNat 64 i) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ valid _ (by omega)

noncomputable def clipped {base : Addr} (c : Resources base) : Invocation base := by
  let v := view (parameters c.cpu) c.cpu
  refine { c with
    cpu := v, authority := restricted_scope _ _, placed := ?_, grants := ?_,
    leftCanonical := ?_, rightCanonical := ?_, modulusValue := ?_, negInverseValue := ?_ }
  · refine ⟨?_, ?_, c.placed.even⟩
    · intro id i fit
      change UInt8.ofBitVec (v.mem.read8 (id.addr c.cpu + BitVec.ofNat 64 i)) = _
      rw [view_mem, restricted_read8]
      exact c.placed.image id i fit
    · intro id
      change v.mem.canExec (id.addr c.cpu) (byteLength id.bytes + 2) = true
      rw [view_mem, restricted_exec (n := byteLength id.bytes + 2) (scope := parameters c.cpu) (m := c.cpu.mem) (fun i hi => code_borrowed c id i hi)]
      exact c.placed.exec id
  · constructor
    · intro off aligned fits
      change (Access.read ((leftInput c.cpu).base + BitVec.ofNat 64 off) .double).permitted
        (restrictMem (parameters c.cpu) c.cpu.mem) = true
      simp only [Access.permitted, Crypto.RISCV64.Width.bytes]
      rw [restricted_read (n := 8) (fun i hi => Or.inl (Or.inr (Or.inr (Or.inl (window c.leftValid fits hi)))))]
      exact c.grants.left off aligned fits
    · intro off aligned fits
      change (Access.read ((rightInput c.cpu).base + BitVec.ofNat 64 off) .double).permitted
        (restrictMem (parameters c.cpu) c.cpu.mem) = true
      simp only [Access.permitted, Crypto.RISCV64.Width.bytes]
      rw [restricted_read (n := 8) (fun i hi => Or.inl (Or.inr (Or.inr (Or.inr (window c.rightValid fits hi)))))]
      exact c.grants.right off aligned fits
    · intro op off aligned fits
      change (Access.read ((constants c.cpu op).base + BitVec.ofNat 64 off) .double).permitted
        (restrictMem (parameters c.cpu) c.cpu.mem) = true
      simp only [Access.permitted, Crypto.RISCV64.Width.bytes]
      rw [restricted_read (n := 8) (fun i hi => Or.inl (Or.inr (Or.inl ⟨op, window (c.constantValid op) fits hi⟩)))]
      exact c.grants.table op off aligned fits
    · intro off aligned fits
      change (Access.write ((destination c.cpu).base + BitVec.ofNat 64 off) .double).permitted
        (restrictMem (parameters c.cpu) c.cpu.mem) = true
      simp only [Access.permitted, Crypto.RISCV64.Width.bytes]
      rw [restricted_write (n := 8) (fun i hi => Or.inl (window c.resultValid fits hi))]
      exact c.grants.result off aligned fits
    · intro off aligned fits
      change (Access.read ((stack c.cpu).base + BitVec.ofNat 64 off) .double).permitted
        (restrictMem (parameters c.cpu) c.cpu.mem) = true
      simp only [Access.permitted, Crypto.RISCV64.Width.bytes]
      rw [restricted_read (n := 8) (fun i hi => Or.inr (Or.inr (window c.stackValid fits hi)))]
      exact c.grants.stackRead off aligned fits
    · intro off aligned fits
      change (Access.write ((stack c.cpu).base + BitVec.ofNat 64 off) .double).permitted
        (restrictMem (parameters c.cpu) c.cpu.mem) = true
      simp only [Access.permitted, Crypto.RISCV64.Width.bytes]
      rw [restricted_write (n := 8) (fun i hi => Or.inr (window c.stackValid fits hi))]
      exact c.grants.stackWrite off aligned fits
  · change (inputCoefficients v.mem (leftInput c.cpu).base).canonical
    simpa only [v, inputCoefficients, view_mem, readLimbs, restricted_read64] using c.leftCanonical
  · change (inputCoefficients v.mem (rightInput c.cpu).base).canonical
    simpa only [v, inputCoefficients, view_mem, readLimbs, restricted_read64] using c.rightCanonical
  · intro op
    change readLimbs v.mem (constants c.cpu op).base = _
    simpa only [v, view_mem, readLimbs, restricted_read64] using c.modulusValue op
  · change v.mem.read64 ((constants c.cpu .multiply).base + 48#64) = _
    simpa only [v, view_mem, restricted_read64] using c.negInverseValue

theorem Path.rebase {start anchor curr out : CPU} {events : List (List Access)}
    (path : Path start curr events out) (same : ∀ id : Image, id.addr start = id.addr anchor) :
    Path anchor curr events out := by
  induction path with
  | nil => exact .nil _
  | segment id head _ ih =>
    rw [same id] at head
    exact .segment id head ih

theorem restore_path {scope : BorrowScope} {start curr out : CPU}
    {events : List (List Access)} (path : Path start curr events out) {actual : CPU}
    (eq : curr = view scope actual) :
    ∃ final, Path start actual events final ∧ out = view scope final ∧
      ∀ p, ¬ scope.exclusive p → final.mem.cells p = actual.mem.cells p := by
  induction path generalizing actual with
  | nil => exact ⟨actual, .nil _, eq, fun _ _ => rfl⟩
  | segment id head _ ih =>
    obtain ⟨mid, before, eq, untouched⟩ := restore_replay head actual eq
    obtain ⟨out, after, final, frame⟩ := ih eq
    exact ⟨out, .segment id before after, final, fun p hp => (frame p hp).trans (untouched p hp)⟩

end Crypto.BlsFp2MulStandard.RISCV64
