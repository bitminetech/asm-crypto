import Proofs.BlsG2Mul.RISCVStandardAmbientWindows
import Proofs.BlsG2Mul.RISCVStandardSerial
import Proofs.BlsG2Mul.RISCVStandardPlatform

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 5500000

namespace Crypto.BlsG2Mul.Standard.RISCV64
open Crypto.BlsG2Add.RISCV64 (ReadWindow WriteWindow)
open Crypto.RISCV64.Linked (Replay)
open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem restrictMem restricted_scope restricted_read
  restricted_write restricted_read8 restricted_read64 restricted_exec restore_replay)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Neg (readFp2)

private theorem window {r : Region} (valid : r.Valid) {off : Nat}
    (fits : off + 8 ≤ r.bytes) {i : Nat} (hi : i < 8) :
    r.Contains (r.base + BitVec.ofNat 64 off + BitVec.ofNat 64 i) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ valid _ (by omega)

private theorem restrictRead {scope : BorrowScope} {mem : Crypto.RISCV64.Memory} {r : Region}
    (valid : r.Valid) (grant : ReadWindow r mem) (held : ∀ p, r.Contains p → scope.protected p) :
    ReadWindow r (restrictMem scope mem) := by
  intro off alignment fits
  simp only [Access.permitted, Crypto.RISCV64.Width.bytes]
  rw [restricted_read (n := 8) (fun i hi => held _ (window valid fits hi))]
  exact grant off alignment fits

private theorem restrictWrite {scope : BorrowScope} {mem : Crypto.RISCV64.Memory} {r : Region}
    (valid : r.Valid) (grant : WriteWindow r mem) (held : ∀ p, r.Contains p → scope.exclusive p) :
    WriteWindow r (restrictMem scope mem) := by
  intro off alignment fits
  simp only [Access.permitted, Crypto.RISCV64.Width.bytes]
  rw [restricted_write (n := 8) (fun i hi => held _ (window valid fits hi))]
  exact grant off alignment fits


theorem restrict_suffix {sc : BorrowScope} {m : Crypto.RISCV64.Memory} {base code bytes}
    (h : Suffix m base code bytes) : Suffix (restrictMem sc m) base code bytes := by
  intro i fit
  rw [restricted_read8]
  exact h i fit

noncomputable def clip {base : Addr} (c : Resources base) : Invocation base := by
  let v := view (scopeAt c.cpu) c.cpu
  refine { c with
    cpu := v
    permissions := restricted_scope _ _
    placed := ?_
    padding := ⟨restrict_suffix c.padding.main,restrict_suffix c.padding.addition,restrict_suffix c.padding.doubling⟩
    literal := by
      intro i
      change (restrictMem (scopeAt c.cpu) c.cpu.mem).read8 _ = _
      rw [restricted_read8]
      exact c.literal i
    readSource := restrictRead (scope := scopeAt c.cpu) c.sourceValid c.readSource (fun _ h => .inl (.inr (.inr (.inr (.inr (.inr (.inl h)))))))
    readOne := restrictRead (scope := scopeAt c.cpu) c.oneValid c.readOne (fun _ h => .inl (.inr (.inr (.inl h))))
    readPool := restrictRead (scope := scopeAt c.cpu) c.poolValid c.readPool (fun _ h => .inl (.inr (.inr (.inr (.inl h)))))
    readInfinity := restrictRead (scope := scopeAt c.cpu) c.infinityValid c.readInfinity (fun _ h => .inl (.inr (.inr (.inr (.inr (.inl h))))))
    readScalar := restrictRead (scope := scopeAt c.cpu) c.scalarValid c.readScalar (fun _ h => .inl (.inr (.inr (.inr (.inr (.inr (.inr (h))))))))
    readOutput := restrictRead (scope := scopeAt c.cpu) c.outputValid c.readOutput (fun _ h => .inr (.inl h))
    readStack := restrictRead (scope := scopeAt c.cpu) c.stackValid c.readStack (fun _ h => .inr (.inr h))
    oneMatches := by simpa only [v, readWords, view_mem, restricted_read64] using c.oneMatches
    readArithmetic := fun op => restrictRead (scope := scopeAt c.cpu) (c.arithmeticValid op) (c.readArithmetic op)
      (fun _ h => .inl (.inr (.inl ⟨op, h⟩)))
    writeStack := restrictWrite (scope := scopeAt c.cpu) c.stackValid c.writeStack (fun _ h => .inr h)
    writeOutput := restrictWrite (scope := scopeAt c.cpu) c.outputValid c.writeOutput (fun _ h => .inl h)
    canonical := ?_
    modulusMatches := ?_
    arithmeticModulus := ?_
    inverseMatches := ?_ }
  · refine ⟨clipped_loaded _ _ _ c.placed.loaded,?_,c.placed.even⟩
    intro id
    change v.mem.canExec (extent c.cpu id).base (extent c.cpu id).bytes = true
    rw [view_mem, restricted_exec (n := (extent c.cpu id).bytes) (scope := scopeAt c.cpu)
      (m := c.cpu.mem) (fun i hi => .inl (.inl ⟨id, caller_region_contains_offset _ (c.codeValid id) i hi⟩))]
    exact c.placed.exec id
  · intro op
    simpa only [v, readWords, view_mem, restricted_read64] using c.arithmeticModulus op
  · intro i
    simpa only [v,readFp2,readWords,view_mem,restricted_read64] using c.canonical i
  · simpa only [v, readWords, view_mem, restricted_read64] using c.modulusMatches
  · simpa only [v, view_mem, restricted_read64] using c.inverseMatches

theorem linked_at_view (sc : BorrowScope) (s : CPU) : linkedAt (view sc s) = linkedAt s := by
  unfold linkedAt
  congr 1

#print axioms clip
#print axioms linked_at_view
end Crypto.BlsG2Mul.Standard.RISCV64
