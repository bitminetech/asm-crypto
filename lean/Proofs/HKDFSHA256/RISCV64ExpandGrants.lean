import Proofs.HKDFSHA256.RISCV64ExpandExecution
import Proofs.BlsFp6Mul.RISCVViewReplay

namespace Crypto.HKDFSHA256.RISCV64

open Crypto.Baseline Crypto.RISCV64 Crypto.RISCV64.SailPort Crypto.Reference
open Crypto.HMACSHA256 (EncodedByteList Routine)
open Crypto.HMACSHA256.RISCV64
  (RoutineGrant ShaCode routineAddress shaAddress key finish ProgramStep ProgramExecution
   Op decodeAt permitted_access_borrow)
open Crypto.ARM64.Imported (caller_region_contains_offset allPerm_true_iff)
open Crypto.BlsFp6Mul.RISCV64
  (view restrictMem restrictPerm restricted_read8 restricted_read64 restricted_read restricted_exec
   restricted_write restricted_scope view_pc view_mem view_register restrict_write8)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

private theorem clip_encoded {scope : BorrowScope} {m : Crypto.RISCV64.Memory} {base : Addr} {value : ByteList}
    (data : EncodedByteList m base value) : EncodedByteList (restrictMem scope m) base value := by
  exact ⟨by simpa using data.size, by simpa using data.offset, by simpa using data.count,
    fun i => by simpa using data.bytes i⟩

theorem ExpandCall.clipped {base : Addr} {s : CPU} {b : ExpandBuffers} {prk info : ByteList} {length : Nat}
    (c : ExpandCall base s b prk info length)
    (expandRAM : RAMWindow (routineAddress base expand) expand.image.size)
    (keyRAM : RAMWindow (routineAddress base key) key.image.size)
    (finishRAM : RAMWindow (routineAddress base finish) finish.image.size) :
    ExpandCall base (view (b.scope (expandCode base)) s) b prk info length := by
  let scope := b.scope (expandCode base)
  have routine {r : Routine} (grant : RoutineGrant base r s.mem)
      (owned : ∀ p, (⟨routineAddress base r, r.image.size⟩ : Region).Contains p → scope.protected p)
      (valid : (⟨routineAddress base r, r.image.size⟩ : Region).Valid) :
      RoutineGrant base r (restrictMem scope s.mem) := by
    refine ⟨fun i hi => ?_, grant.aligned, ?_⟩
    · simpa only [restricted_read8] using grant.loaded i hi
    · rw [restricted_exec (fun i hi => owned _ (caller_region_contains_offset _ valid i hi))]
      exact grant.executable
  have shaByte (i : Nat) (hi : i < image.size) :
      scope.protected (shaAddress base + BitVec.ofNat 64 i) :=
    .inl (.inl (.inr (.inr (.inr (caller_region_contains_offset _ c.shaCode.valid i hi)))))
  have sha : ShaCode (shaAddress base) (restrictMem scope s.mem) := by
    refine ⟨fun i hi => ?_, c.shaCode.aligned, c.shaCode.valid, ?_, ?_, ?_⟩
    · simpa only [restricted_read8] using c.shaCode.loaded i hi
    · rw [restricted_read shaByte]
      exact c.shaCode.readable
    · have bound : codeEnd ≤ image.size := by decide +kernel
      rw [restricted_exec (fun i hi => shaByte i (hi.trans_le bound))]
      exact c.shaCode.executable
    · intro i hi
      let addr := shaAddress base + BitVec.ofNat 64 i
      have separate : ¬ scope.exclusive addr := c.valid.codeReadOnly addr
        (.inr (.inr (.inr (caller_region_contains_offset _ c.shaCode.valid i hi))))
      change (((restrictMem scope s.mem).perm addr).w && !((restrictMem scope s.mem).perm addr).x) = false
      exact Bool.eq_false_iff.mpr (fun grant => separate ((restricted_scope scope s.mem).write addr grant))
  exact {
    c with
    data := { c.data with
      prkBytes := clip_encoded c.data.prkBytes
      infoBytes := clip_encoded c.data.infoBytes
      lengthBytes := by simpa using c.data.lengthBytes
      scratchBytes := by simpa using c.data.scratchBytes
      outputBytes := by simpa using c.data.outputBytes }
    code := routine c.code (fun _ h => .inl (.inl (.inl h))) expandRAM.noWrap
    keyCode := routine c.keyCode (fun _ h => .inl (.inl (.inr (.inl h)))) keyRAM.noWrap
    finishCode := routine c.finishCode (fun _ h => .inl (.inl (.inr (.inr (.inl h))))) finishRAM.noWrap
    shaCode := sha
    prkRead := by
      rw [view_mem, restricted_read (scope := scope) (fun i hi => Or.inl (.inr (.inl (caller_region_contains_offset _ c.valid.prk i hi))))]
      exact c.prkRead
    infoRead := by
      rw [view_mem, restricted_read (scope := scope) (fun i hi => Or.inl (.inr (.inr (.inl (caller_region_contains_offset _ c.valid.info i hi)))))]
      exact c.infoRead
    lengthRead := by
      change (restrictMem scope s.mem).canRead b.lengthRegion.base b.lengthRegion.bytes = true
      rw [restricted_read (scope := scope) (fun i hi => Or.inl (.inr (.inr (.inr (caller_region_contains_offset _ c.valid.length i hi)))))]
      exact c.lengthRead
    scratchRead := by
      rw [view_mem, restricted_read (scope := scope) (fun i hi => Or.inr (.inl (caller_region_contains_offset _ c.valid.scratch i hi)))]
      exact c.scratchRead
    scratchWrite := by
      rw [view_mem, restricted_write (scope := scope) (fun i hi => Or.inl (caller_region_contains_offset _ c.valid.scratch i hi))]
      exact c.scratchWrite
    outputHeaderRead := by
      rw [view_mem, restricted_read (scope := scope) (fun i hi => Or.inr (.inr (.inl (caller_region_contains_offset _ c.valid.output i
        (hi.trans_le c.data.outputMin)))))]
      exact c.outputHeaderRead
    outputWrite := by
      rw [view_mem, restricted_write (scope := scope) (fun i hi => Or.inr (.inl (caller_region_contains_offset _ c.valid.output i hi)))]
      exact c.outputWrite
    stackRead := by
      intro p on
      have keep (i : Nat) (hi : i < 1) : scope.protected (p + BitVec.ofNat 64 i) := by
        have z : i = 0 := by omega
        simpa [z] using (Or.inr (.inr (.inr on)) : scope.protected p)
      rw [view_mem, restricted_read keep]
      exact c.stackRead p on
    stackWrite := by
      intro p on
      have keep (i : Nat) (hi : i < 1) : scope.exclusive (p + BitVec.ofNat 64 i) := by
        have z : i = 0 := by omega
        simpa [z] using (Or.inr (.inr on) : scope.exclusive p)
      rw [view_mem, restricted_write keep]
      exact c.stackWrite p on }

@[simp] private theorem restrict_write8_eq (scope : BorrowScope) (m : Crypto.RISCV64.Memory) (p : Addr) (v : BitVec 8) :
    restrictMem scope (m.write8 p v) = (restrictMem scope m).write8 p v :=
  restrict_write8 scope m p v

private theorem scalar_view (scope : BorrowScope) (op : Crypto.RISCV64.Instruction) (s : CPU) :
    op.step (view scope s) = view scope (op.step s) := by
  rcases op with ⟨op, width⟩
  cases op
  case load w d base off =>
    cases w <;> simp [Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load, view,
      Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.write,
      Crypto.RISCV64.CPU.reg]
  case store w r base off =>
    cases w <;> simp [Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.store, view,
      Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.write, Crypto.RISCV64.CPU.reg]
  case branch b x y off =>
    simp only [Crypto.RISCV64.Instruction.step, view_register]
    split <;> rfl
  all_goals rfl

private theorem permitted_lift (scope : BorrowScope) (m : Crypto.RISCV64.Memory) (a : Access)
    (granted : a.permitted (restrictMem scope m) = true) : a.permitted m = true := by
  have rights := permitted_access_borrow (restricted_scope scope m) a granted
  cases a with
  | fetch p n =>
    have read : ∀ i < n, scope.protected (p + BitVec.ofNat 64 i) :=
      fun i hi => rights.1 _ ⟨i, hi, rfl⟩
    simpa only [Access.permitted, restricted_exec read] using granted
  | read p w =>
    have read : ∀ i < w.bytes, scope.protected (p + BitVec.ofNat 64 i) :=
      fun i hi => rights.1 _ ⟨i, hi, rfl⟩
    simpa only [Access.permitted, restricted_read read] using granted
  | write p w =>
    have written : ∀ i < w.bytes, scope.exclusive (p + BitVec.ofNat 64 i) :=
      fun i hi => rights.2.1 _ ⟨i, hi, rfl⟩
    simpa only [Access.permitted, restricted_write written] using granted

private theorem width_store_outside (m : Crypto.RISCV64.Memory) (addr p v : Addr) (w : Width)
    (outside : w.bytes ≤ (p - addr).toNat) : (w.store m addr v).cells p = m.cells p := by
  cases w with
  | byte =>
    apply Crypto.ARM64.Imported.cells_write8_outside
    intro same
    subst p
    simp [Width.bytes] at outside
  | word => exact Crypto.ARM64.Imported.write32_cells_outside _ _ _ _ outside
  | double => exact Crypto.ARM64.Imported.write64_cells_outside _ _ _ _ outside

private theorem scalar_frame (scope : BorrowScope) (s : CPU) (i : Crypto.RISCV64.Instruction)
    (rights : ∀ a ∈ i.observations s, Crypto.Baseline.CallAccess scope (memoryEvent a))
    (p : Addr) (outside : ¬scope.exclusive p) : (i.step s).mem.cells p = s.mem.cells p := by
  rcases i with ⟨op, width⟩
  cases op <;> simp only [Crypto.RISCV64.Instruction.step, Crypto.RISCV64.memory_advance,
    Crypto.RISCV64.memory_put, Crypto.RISCV64.memory_write]
  case store w src base off =>
    let addr := s.reg base + off
    have allowed := rights (.write addr w) (by simp [Crypto.RISCV64.Instruction.observations,
      Crypto.RISCV64.Op.accesses, addr])
    apply width_store_outside
    by_contra! hit
    exact outside (allowed.2.1 _ ⟨(p - addr).toNat, hit,
      (Crypto.ARM64.Imported.address_reconstruct addr p).symm⟩)
  case branch => split <;> rfl


private theorem observations_view (scope : BorrowScope) (s : CPU) (i : Instruction) :
    i.observations (view scope s) = i.observations s := by
  rcases i with ⟨op, width⟩
  cases op <;> rfl

private theorem local_step_view (scope : BorrowScope) (s : CPU) (op : Crypto.HMACSHA256.RISCV64.Op) :
    op.step (view scope s) = view scope (op.step s) := by
  cases op with
  | scalar i => exact scalar_view scope i s
  | _ => rfl

private theorem local_accesses_view (scope : BorrowScope) (s : CPU) (op : Crypto.HMACSHA256.RISCV64.Op) :
    op.accesses (view scope s) = op.accesses s := by
  cases op with
  | scalar i => exact observations_view scope s i
  | _ => rfl

private theorem original_accesses {scope : BorrowScope} {s : CPU} {events : List Access}
    (allowed : events.all (Access.permitted (restrictMem scope s.mem)) = true) :
    events.all (Access.permitted s.mem) = true :=
  List.all_eq_true.mpr fun a hit => permitted_lift scope s.mem a (List.all_eq_true.mp allowed a hit)

private theorem scoped_events {scope : BorrowScope} {s : CPU} {events : List Access}
    (allowed : events.all (Access.permitted (restrictMem scope s.mem)) = true) (a : Access)
    (hit : a ∈ events) : CallAccess scope (memoryEvent a) :=
  permitted_access_borrow (restricted_scope scope s.mem) a (List.all_eq_true.mp allowed a hit)

attribute [local irreducible] shaAddress

private theorem sha_fetch_view (scope : BorrowScope) (actual : CPU) (base : Addr) :
    fetched base (view scope actual) = fetched base actual := by
  unfold fetched
  simp only [view_mem, view_pc, restricted_read8]

private theorem checked_of_fetch {base : Addr} {actual : CPU} {i : Instruction}
    (hit : fetched base actual = some i)
    (allowed : (i.observations actual).all (Access.permitted actual.mem) = true) :
    checkedStep base actual = some (i.step actual, i.observations actual, i.op == .ret) := by
  rw [checkedStep, hit]
  simp only [allowed, if_true]

private theorem restoreSHA {scope : BorrowScope} {base : Addr} {actual next : CPU}
    {events : List Access} {returned : Bool}
    (checked : checkedStep base (view scope actual) = some (next, events, returned)) :
    ∃ middle, checkedStep base actual = some (middle, events, returned) ∧
      next = view scope middle ∧
      (∀ p, ¬scope.exclusive p → middle.mem.cells p = actual.mem.cells p) ∧
      ∀ a ∈ events, CallAccess scope (memoryEvent a) := by
  unfold checkedStep at checked
  rw [sha_fetch_view] at checked
  split at checked
  · contradiction
  · rename_i i fetchedActual
    simp only [observations_view, view_mem] at checked
    split at checked
    · rename_i allowed
      have original := original_accesses (s := actual) allowed
      have rights := scoped_events (s := actual) allowed
      have run := checked_of_fetch fetchedActual original
      simp only [Option.some.injEq, Prod.mk.injEq] at checked
      obtain ⟨step, rfl, rfl⟩ := checked
      exact ⟨i.step actual, run, step.symm.trans (scalar_view scope i actual),
        scalar_frame scope actual i rights, rights⟩
    · contradiction

private theorem restoreExpandStep {scope : BorrowScope} {base : Addr} {actual next : CPU}
    {events : List Access} (first : ProgramStep base (view scope actual) events next) :
    ∃ middle, ProgramStep base actual events middle ∧ next = view scope middle ∧
      (∀ p, ¬scope.exclusive p → middle.mem.cells p = actual.mem.cells p) ∧
      ∀ a ∈ events, CallAccess scope (memoryEvent a) := by
  cases first with
  | @hmac r _ op body fetched allowed =>
    simp only [local_accesses_view, view_mem] at allowed
    simp only [view_pc, view_mem] at fetched
    have mem : (restrictMem scope actual.mem).read8 = actual.mem.read8 :=
      funext (restricted_read8 scope actual.mem)
    rw [mem] at fetched
    simp only [local_accesses_view]
    refine ⟨op.step actual, .hmac body fetched (original_accesses allowed),
      local_step_view scope actual op, ?_, scoped_events allowed⟩
    cases op with
    | scalar i => exact scalar_frame scope actual i (scoped_events allowed)
    | _ => exact fun _ _ => rfl
  | sha checked =>
    obtain ⟨middle, run, view, frame, rights⟩ := restoreSHA checked
    exact ⟨middle, .sha run, view, frame, rights⟩

theorem restoreExpandExecution {scope : BorrowScope} {base : Addr} {small output : CPU}
    {events : List (List Access)} (path : ProgramExecution base small events output)
    (actual : CPU) (seen : small = view scope actual) :
    ∃ out, ProgramExecution base actual events out ∧ output = view scope out ∧
      (∀ p, ¬scope.exclusive p → out.mem.cells p = actual.mem.cells p) ∧
      ∀ event ∈ events, ∀ a ∈ event, CallAccess scope (memoryEvent a) := by
  induction path generalizing actual with
  | nil => exact ⟨actual, .nil _, seen, fun _ _ => rfl, by simp⟩
  | @cons small next output events rest first tail ih =>
    obtain ⟨middle, head, eq, frame, rights⟩ := restoreExpandStep (seen ▸ first)
    obtain ⟨out, body, final, still, owned⟩ := ih middle eq
    refine ⟨out, .cons head body, final, fun p away => (still p away).trans (frame p away), ?_⟩
    intro event member
    rcases List.mem_cons.mp member with rfl | later
    · exact rights
    · exact owned event later


private theorem exclusive_cell {scope : BorrowScope} {m : Crypto.RISCV64.Memory} {p : Addr}
    (held : scope.exclusive p) : (restrictMem scope m).cells p = m.cells p := by
  have protectedCell : scope.protected p := .inr held
  simp only [restrictMem, restrictPerm, if_pos protectedCell, decide_true, Bool.and_true]
  cases cell : m.cells p with
  | none => rfl
  | some pair =>
    rcases pair with ⟨perm, value⟩
    cases perm with
    | none => rfl
    | some flags => cases flags <;> simp [held]

private theorem restore_encoded {scope : BorrowScope} {m : Crypto.RISCV64.Memory}
    {base : Addr} {value : ByteList}
    (encoded : EncodedByteList (restrictMem scope m) base value) :
    EncodedByteList m base value := by
  exact ⟨by simpa using encoded.size, by simpa using encoded.offset, by simpa using encoded.count,
    fun i => by simpa using encoded.bytes i⟩

theorem ExpandResult.restore {scope : BorrowScope} {s out : CPU} {b : ExpandBuffers} {prk info : ByteList}
    {length : Nat} (result : ExpandResult b (view scope s) (view scope out) prk info length (fun _ => True))
    (frame : ∀ p, ¬scope.exclusive p → out.mem.cells p = s.mem.cells p) :
    ExpandResult b s out prk info length (fun _ => True) := by
  refine ⟨result.status, result.sp, result.pc, result.saved, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro fail p _ away
    by_cases held : scope.exclusive p
    · have same := result.failure fail p trivial away
      simp only [view_mem, exclusive_cell held] at same
      exact same
    · exact frame p held
  · exact fun ok => restore_encoded (result.success ok)
  · intro ok
    simpa only [view_mem, restricted_read64] using result.scratchSize ok
  · intro ok i
    simpa only [view_mem, restricted_read8] using result.scratchInfo ok i
  · exact fun ok len steps => restore_encoded (result.scratchInner ok len steps)
  · intro p _ outsideStack outsideScratch outsideOutput
    by_cases held : scope.exclusive p
    · have same := result.frame p trivial outsideStack outsideScratch outsideOutput
      simp only [view_mem, exclusive_cell held] at same
      exact same
    · exact frame p held

end Crypto.HKDFSHA256.RISCV64
