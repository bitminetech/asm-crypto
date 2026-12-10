import Proofs.BlsG1Uncompress.RISCVSerialPair

set_option maxRecDepth 20000
set_option maxHeartbeats 1000000
namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.Baseline (BorrowScope)
open Crypto.RISCV64 (CPU Addr Memory)
open Crypto.RISCV64.SailPort (RAMWindow)
open Crypto.BlsFp6Mul.RISCV64 (view restrictMem restrictPerm restricted_exec view_mem)
open Crypto.BlsFpNeg.ARM64 (readWords)

def rejectScope (base : Addr) (s : CPU) : BorrowScope where
  shared p := (scope base s).shared p ∨ (callerOutput s).Contains p
  exclusive p := (callerStack s).Contains p

theorem reject_scope_exclusive {base : Addr} {s : CPU} {p : Addr} :
    (rejectScope base s).exclusive p → (scope base s).exclusive p :=
  Or.inl

theorem reject_scope_protected {base : Addr} {s : CPU} {p : Addr} :
    (rejectScope base s).protected p ↔ (scope base s).protected p := by
  change (_ ∨ _ ) ∨ _ ↔ _ ∨ (_ ∨ _)
  constructor
  · rintro ((shared | out) | stack)
    · exact Or.inl shared
    · exact Or.inr (Or.inr out)
    · exact Or.inr (Or.inl stack)
  · rintro (shared | (stack | out))
    · exact Or.inl (Or.inl shared)
    · exact Or.inr stack
    · exact Or.inl (Or.inr out)

noncomputable abbrev rejectView (base : Addr) (s : CPU) : CPU := view (rejectScope base s) s

theorem reject_bytes (base : Addr) (s : CPU) : callerBytes (rejectView base s) = callerBytes s := by
  apply Vector.ext
  intro i fits
  simp only [callerBytes, Crypto.BlsG1Uncompress.ARM64.readMemoryBytes, Vector.getElem_ofFn,
    Crypto.BlsFp6Mul.RISCV64.view_register, view_mem, Crypto.BlsFp6Mul.RISCV64.restricted_read8]

theorem reject_memory {base : Addr} {s : CPU} (h : CallerMemory s) : CallerMemory (rejectView base s) :=
  ⟨h.room, h.stackAlign, h.inputAlign, h.outputAlign, h.inputValid, h.outputValid,
    h.stackInput, h.stackOutput, h.outputInput,
    fun p hit => view_read_byte (.inl (.inl (.inl hit))) (h.readInput p hit),
    fun p hit => view_read_byte (.inr hit) (h.readStack p hit),
    fun p hit => view_write_byte hit (h.writeStack p hit)⟩

theorem reject_image {base : Addr} {s : CPU} (h : CallerImage base s) : CallerImage base (rejectView base s) := by
  refine ⟨?_, ?_, h.aligned, h.validLiteral, h.alignedLiteral, ?_, ?_, ?_, h.separated⟩
  · intro i j inside
    simpa only [view_mem, Crypto.BlsFp6Mul.RISCV64.restricted_read8] using h.loaded i j inside
  · intro i
    have place := h.placed i
    have held := fun j limit => reject_scope_protected.mpr ((caller_code h i).held j limit)
    exact ⟨place.window, (restricted_exec held).trans place.executable, place.packed⟩
  · intro k p inside
    exact view_read_byte (.inl (.inl (.inr (.inr ⟨k, inside⟩)))) (h.readLiteral k p inside)
  · intro k
    rw [view_mem, Crypto.BlsG1Uncompress.ARM64.readWords_view]
    exact h.words k
  · intro k hit
    simpa only [view_mem, Crypto.BlsFp6Mul.RISCV64.restricted_read64] using h.inverse k hit

theorem restrict_reject_again (base : Addr) (s : CPU) :
    restrictMem (scope base s) (restrictMem (rejectScope base s) s.mem) =
      restrictMem (rejectScope base s) s.mem := by
  classical
  unfold restrictMem
  congr 1
  funext p
  by_cases held : (rejectScope base s).protected p
  · have outer := reject_scope_protected.mp held
    by_cases writer : (rejectScope base s).exclusive p
    · have wide := reject_scope_exclusive writer
      cases h : s.mem.cells p with
      | none => simp [h]
      | some cell =>
        obtain ⟨perm, byte⟩ := cell
        cases perm <;> simp [h, restrictPerm, held, outer, writer, wide]
    · cases h : s.mem.cells p with
      | none => simp [h]
      | some cell =>
        obtain ⟨perm, byte⟩ := cell
        cases perm <;> simp [h, restrictPerm, held, outer, writer]
  · have outer := fun h => held (reject_scope_protected.mpr h)
    simp only [restrictPerm, if_neg held, if_neg outer]
    cases h : s.mem.cells p <;> simp [h]

theorem reject_proof_view (base : Addr) (s : CPU) : proofView base (rejectView base s) = rejectView base s := by
  change { s with mem := restrictMem (scope base s) (restrictMem (rejectScope base s) s.mem) } =
    { s with mem := restrictMem (rejectScope base s) s.mem }
  rw [restrict_reject_again]

theorem serial_reject_pair {base : Addr} {s t : CPU} (pcS : s.pc = base) (pcT : t.pc = base)
    (same : SamePublic s t) (memoryS : CallerMemory s) (memoryT : CallerMemory t)
    (imageS : CallerImage base s) (imageT : CallerImage base t)
    (ramS : ∀ p, (scope base s).protected p → RAMWindow p 1)
    (ramT : ∀ p, (scope base t).protected p → RAMWindow p 1)
    (bad : Crypto.BlsG1Uncompress.reference (callerBytes s) = none) :
    ∃ events left right, events.length ≤ instructionBound ∧ LinkedRun base (rejectView base s) events left ∧
      LinkedRun base (rejectView base t) events right ∧
      SerialResult s left ∧ SerialResult t right ∧ SerialABI s left ∧ SerialABI t right := by
  have sameViews : SamePublic (rejectView base s) (rejectView base t) :=
    ⟨same.stack, same.input, same.output, same.link, (reject_bytes base s).trans (same.bytes.trans (reject_bytes base t).symm)⟩
  have badT := (congrArg Crypto.BlsG1Uncompress.reference same.bytes).symm.trans bad
  have impossible (q : CPU) (b : Crypto.BlsG1Uncompress.reference (callerBytes q) = none)
      (a : (Crypto.BlsG1Uncompress.reference (callerBytes (rejectView base q))).isSome = true) :
      OutputWritable (rejectView base q) := by
    rw [reject_bytes, b] at a
    cases a
  obtain ⟨events, left, right, count, a, b, resA, resB, abiA, abiB⟩ :=
    serial_paired (s := rejectView base s) (t := rejectView base t) pcS pcT sameViews (reject_memory memoryS) (reject_memory memoryT)
      (reject_image imageS) (reject_image imageT) ramS ramT (impossible s bad) (impossible t badT)
  rw [reject_proof_view] at a b
  have result {q out : CPU} (r : SerialResult (rejectView base q) out) : SerialResult q out :=
    ⟨r.status.trans (congrArg Crypto.BlsG1Uncompress.status (reject_bytes base q)), r.stack,
      fun point hit => r.coordinates point ((congrArg Crypto.BlsG1Uncompress.reference (reject_bytes base q)).trans hit)⟩
  exact ⟨events, left, right, count, a, b, result resA, result resB, abiA.view_origin, abiB.view_origin⟩

end Crypto.BlsG1Uncompress.RISCV64
