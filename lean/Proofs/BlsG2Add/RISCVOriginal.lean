import Proofs.BlsG2Add.RISCVResources
import Proofs.BlsFp6Mul.RISCVViewReplay

set_option autoImplicit false

namespace Crypto.BlsG2Add.RISCV64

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

structure Caller (base : Addr) extends Resources base where
  fetchSuffix : ∀ i, (fits : i < riscvReturnFetchSuffix.size) →
    cpu.mem.read8 (base + BitVec.ofNat 64 (byteLength riscvInstructions + i)) =
      riscvReturnFetchSuffix[i].toBitVec

noncomputable def clip {base : Addr} (c : Caller base) : Invocation base := by
  let v := view (scopeAt c.cpu) c.cpu
  refine { c.toResources with
    cpu := v
    permissions := restricted_scope _ _
    placed := ?_
    readSource := fun side => restrictRead (scope := scopeAt c.cpu) (c.sourceValid side) (c.readSource side)
      (fun _ h => .inl (.inr (.inr (.inr ⟨side,h⟩))))
    readOne := restrictRead (scope := scopeAt c.cpu) c.oneValid c.readOne (fun _ h => .inl (.inr (.inr (.inl h))))
    oneMatches := by simpa only [v, readWords, view_mem, restricted_read64] using c.oneMatches
    readStack := restrictRead (scope := scopeAt c.cpu) c.stackValid c.readStack (fun _ h => .inr (.inr h))
    readPool := restrictRead (scope := scopeAt c.cpu) c.poolValid c.readPool (fun _ h => .inl (.inr (.inl ⟨.multiply, h⟩)))
    readArithmetic := fun op => restrictRead (scope := scopeAt c.cpu) (c.arithmeticValid op) (c.readArithmetic op)
      (fun _ h => .inl (.inr (.inl ⟨op, h⟩)))
    writeStack := restrictWrite (scope := scopeAt c.cpu) c.stackValid c.writeStack (fun _ h => .inr h)
    writeOutput := restrictWrite (scope := scopeAt c.cpu) c.outputValid c.writeOutput (fun _ h => .inl h)
    canonical := ?_
    modulusMatches := ?_
    arithmeticModulus := ?_
    inverseMatches := ?_ }
  · refine ⟨?_, ?_, c.placed.even⟩
    · intro id i fit
      change UInt8.ofBitVec (v.mem.read8 (id.addr c.cpu + BitVec.ofNat 64 i)) = _
      rw [view_mem, restricted_read8]
      exact c.placed.image id i fit
    · intro id
      change v.mem.canExec (extent c.cpu id).base (byteLength id.bytes + 2) = true
      rw [view_mem, restricted_exec (n := byteLength id.bytes + 2) (scope := scopeAt c.cpu)
        (m := c.cpu.mem) (fun i hi => .inl (.inl ⟨id, caller_region_contains_offset _ (c.codeValid id) i hi⟩))]
      exact c.placed.exec id
  · intro op
    simpa only [v, readWords, view_mem, restricted_read64] using c.arithmeticModulus op
  · intro side i
    simpa only [v, inputValue, readFp2, readWords, view_mem, restricted_read64] using c.canonical side i
  · simpa only [v, readWords, view_mem, restricted_read64] using c.modulusMatches
  · simpa only [v, view_mem, restricted_read64] using c.inverseMatches

theorem Path.rebase {start anchor curr out : CPU} {events : List (List Access)}
    (path : Path start curr events out) (same : ∀ id : Image, id.addr start = id.addr anchor) :
    Path anchor curr events out := by
  induction path with
  | nil => exact .nil _
  | segment id head _ ih =>
    rw [same id] at head
    exact .segment id head ih

theorem Path.restore {scope : BorrowScope} {start curr out actual : CPU}
    {events : List (List Access)} (path : Path start curr events out)
    (eq : curr = view scope actual) :
    ∃ final, Path start actual events final ∧ out = view scope final ∧
      ∀ p, ¬scope.exclusive p → final.mem.cells p = actual.mem.cells p := by
  induction path generalizing actual with
  | nil => exact ⟨actual, .nil _, eq, fun _ _ => rfl⟩
  | segment id head _ ih =>
    obtain ⟨mid, before, eq, unchanged⟩ := restore_replay head actual eq
    obtain ⟨final, after, relation, frame⟩ := ih eq
    exact ⟨final, .segment id before after, relation, fun p away => (frame p away).trans (unchanged p away)⟩

end Crypto.BlsG2Add.RISCV64
