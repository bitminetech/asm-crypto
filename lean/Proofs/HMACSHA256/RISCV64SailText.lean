import Proofs.HMACSHA256.RISCV64SailResolver

namespace Crypto.HMACSHA256.RISCV64

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

open Crypto.RISCV64 Crypto.RISCV64.SailPort Crypto.Baseline
open Crypto.ARM64.Imported (allPerm_true_iff canExec_cells_eq read8_of_cell)

def linkedSailText (base p : Addr) : Prop :=
  (∃ j < image.size, p = shaAddress base + BitVec.ofNat 64 j) ∨
  (∃ r ∈ localBodies, ∃ j < r.image.size + 2,
    p = routineAddress base r + BitVec.ofNat 64 j)

/-- The outer schedule preserves the linked image and executable fetch
padding at its instruction boundaries. -/
def KeepsLinkedText (base : Addr) {P : Addr → Prop} (env : MemorySchedule P) : Prop :=
  ∀ tick s p, linkedSailText base p → (env.advance tick s).cells p = s.mem.cells p

/-- Ordinary RAM placement does not depend on the crypto input or state. -/
structure LinkedSailPlacement (base : Addr) : Prop where
  sha : RAMWindow (shaAddress base) image.size
  shaAligned : (shaAddress base).toNat % 8 = 0
  localImages : ∀ r ∈ localBodies, RAMWindow (routineAddress base r) (r.image.size + 2)

/-- The immutable text and lookup bytes at the current symbolic machine. -/
structure LinkedSailText (base : Addr) (s : CPU) : Prop where
  shaLoaded : ImageLoaded (shaAddress base) s.mem
  shaReadOnly : ImageReadOnly (shaAddress base) s.mem
  shaExec : s.mem.canExec (shaAddress base) (codeEnd + 2) = true
  localExec : ∀ r ∈ localBodies, s.mem.canExec (routineAddress base r) (r.image.size + 2) = true

private theorem paddedSHA_fits : codeEnd + 2 ≤ image.size := by decide +kernel

theorem LinkedSailText.resume {base : Addr} {s : CPU} {P : Addr → Prop} {env : MemorySchedule P}
    (h : LinkedSailText base s) (stable : KeepsLinkedText base env) (tick : Nat) :
    LinkedSailText base (s.write (env.advance tick s)) := by
  have shaCell (i : Nat) (inside : i < image.size) :=
    stable tick s _ (Or.inl ⟨i, inside, rfl⟩)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i inside
    exact (read8_of_cell _ (shaCell i inside)).trans (h.shaLoaded i inside)
  · intro i inside
    have perm := shaCell i inside
    have before := h.shaReadOnly i inside
    simp only [Arm64.Memory.perm] at before
    simp only [memory_write, Arm64.Memory.perm, perm, before]
  · have same := canExec_cells_eq _ _ (shaAddress base) (codeEnd + 2)
      (fun i inside => shaCell i (by have := paddedSHA_fits; omega))
    exact same.trans h.shaExec
  · intro r body
    have same := canExec_cells_eq _ _ (routineAddress base r) (r.image.size + 2)
      (fun i inside => stable tick s _ (Or.inr ⟨r, body, i, inside, rfl⟩))
    exact same.trans (h.localExec r body)

theorem LinkedSailText.step {base : Addr} {s out : CPU} {ev : List Access}
    (h : LinkedSailText base s) (step : ProgramStep base s ev out) :
    LinkedSailText base out := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i inside
    exact (read8_of_cell _ (step.protected _ (h.shaReadOnly i inside))).trans
      (h.shaLoaded i inside)
  · intro i inside
    change ((out.mem.perm (shaAddress base + BitVec.ofNat 64 i)).w &&
      !(out.mem.perm (shaAddress base + BitVec.ofNat 64 i)).x) = false
    rw [step.perm]
    exact h.shaReadOnly i inside
  · exact (allPerm_eq_of_perm step.perm _ _ _).trans h.shaExec
  · intro r body
    exact (allPerm_eq_of_perm step.perm _ _ _).trans (h.localExec r body)

/-- Static decoder coverage for the linked bodies outside the HMAC family. -/
def LinkedOtherDecoders (base : Addr) (config : Machine) : Prop :=
  ∀ {r : Routine} {s : CPU} {op : Op}, r ∈ localBodies → (HMACBody r → False) →
    r.fetch (decodeAt r) Op.width (routineAddress base r) s.pc s.mem.read8 = some op →
    LocalDecodeCertificate base config r s op

theorem localSailStep_of_linked_fetch {base : Addr} {config : Machine} {scope : BorrowScope}
    {current : CPU} {r : Routine} {op : Op}
    (static : LocalDecodeCertificate base config r current op)
    (executable : current.mem.canExec (routineAddress base r) (r.image.size + 2) = true)
    (ordinary : RAMWindow (routineAddress base r) (r.image.size + 2))
    (fetched : r.fetch (decodeAt r) Op.width (routineAddress base r) current.pc current.mem.read8 = some op)
    (enabled : (op.accesses current).all (Access.permitted current.mem) = true)
    (memory : ∀ p, scope.protected p → 0x80000000 ≤ p.toNat ∧ p.toNat < 0x100000000)
    (owned : ∀ a ∈ op.accesses current, CallAccess scope (memoryEvent a)) :
    LocalSailStep base config r current op := by
  obtain ⟨_, _, width, minWidth, _, _, _⟩ := static.decode config (fun _ _ => rfl)
  have fetchedWindow := padded_hmac_fetch_placement r base current op fetched
    (width.symm ▸ minWidth) enabled ordinary executable
  have exactWindow : ExactFetchPlacement current.mem current.pc := by
    obtain ⟨even, inRAM, executable⟩ := fetchedWindow
    have footprint : fetchFootprint current.mem current.pc ≤ 4 := by
      unfold fetchFootprint
      split <;> decide
    refine ⟨even, inRAM.prefix footprint, ?_⟩
    apply (allPerm_true_iff current.mem (·.x) current.pc _).mpr
    intro j hj
    exact (allPerm_true_iff current.mem (·.x) current.pc 4).mp executable j
      (Nat.lt_of_lt_of_le hj footprint)
  exact LocalSailStep.of_owned memory owned enabled exactWindow static

private theorem placedLocalStep {base : Addr} {config : Machine} {scope : BorrowScope}
    {current : CPU} {r : Routine} {op : Op} (board : ScalarBoard config)
    (text : LinkedSailText base current) (placement : LinkedSailPlacement base)
    (other : LinkedOtherDecoders base config) (routine : r ∈ localBodies)
    (fetched : r.fetch (decodeAt r) Op.width (routineAddress base r) current.pc current.mem.read8 = some op)
    (enabled : (op.accesses current).all (Access.permitted current.mem) = true)
    (memory : ∀ p, scope.protected p → 0x80000000 ≤ p.toNat ∧ p.toNat < 0x100000000)
    (owned : ∀ a ∈ op.accesses current, CallAccess scope (memoryEvent a)) :
    LocalSailStep base config r current op := by
  have localStatic : LocalDecodeCertificate base config r current op := by
    by_cases localBody : HMACBody r
    · exact LocalDecodeCertificate.hmac_body localBody board fetched
    · exact other routine localBody fetched
  exact localSailStep_of_linked_fetch localStatic (text.localExec r routine) (placement.localImages r routine)
    fetched enabled memory owned

private theorem checked_has_fetch {address : Addr} {current after : CPU}
    {events : List Access} {returned : Bool}
    (checked : checkedStep address current = some (after, events, returned)) :
    ∃ i : Instruction, fetched address current = some i := by
  cases result : fetched address current with
  | none =>
    unfold checkedStep at checked
    rw [result] at checked
    contradiction
  | some i => exact ⟨i, rfl⟩

theorem shaSailStep_of_linked_fetch {base : Addr} {config : Machine} {scope : BorrowScope}
    {current after : CPU} {events : List Access} {returned : Bool}
    (board : ScalarBoard config) (loaded : ImageLoaded (shaAddress base) current.mem)
    (executable : current.mem.canExec (shaAddress base) (codeEnd + 2) = true)
    (ordinary : RAMWindow (shaAddress base) image.size) (aligned : (shaAddress base).toNat % 8 = 0)
    (checked : checkedStep (shaAddress base) current = some (after, events, returned))
    (memory : ∀ p, scope.protected p → 0x80000000 ≤ p.toNat ∧ p.toNat < 0x100000000)
    (owned : ∀ a ∈ events, CallAccess scope (memoryEvent a))
    (shaCert : ∀ (m : Machine), DecodeProfile m → ∀ {off : Nat} {i : Instruction},
      Crypto.RISCV64.decodeAt off = some i → SHAImageDecodeAt m off ∧ validOperands i.op = true) :
    SHASailStep (shaAddress base) config current := by
  obtain ⟨i, actual⟩ := checked_has_fetch checked
  let address := shaAddress base
  let offset := (current.pc - address).toNat
  have same : fetched address current = Crypto.RISCV64.decodeAt offset :=
    fetch_loaded address current loaded
  have legacy : Crypto.RISCV64.decodeAt offset = some i := same.symm.trans actual
  have certify (m : Machine) (equal : SystemRegistersAgree config m) : SHAImageDecodeAt m offset :=
    (shaCert m (board.of_system equal).decode (off := offset) (i := i) legacy).1
  have access : FetchPlacement current.mem current.pc :=
    decoded_fetch_placement (base := address) (pc := current.pc) (m := current.mem) (i := i)
      legacy ordinary aligned executable
  have valid (j : Instruction) (got : fetched address current = some j) : validOperands j.op = true :=
    (shaCert config board.decode (off := offset) (i := j) (same.symm.trans got)).2
  exact SHASailStep.of_owned (base := address) (config := config) (s := current)
    (after := after) (ev := events) (returned := returned) (scope := scope)
    checked memory owned loaded certify access valid

private theorem placedSHAStep {base : Addr} {config : Machine} {scope : BorrowScope}
    {current after : CPU} {events : List Access} {returned : Bool}
    (board : ScalarBoard config) (text : LinkedSailText base current)
    (placement : LinkedSailPlacement base)
    (checked : checkedStep (shaAddress base) current = some (after, events, returned))
    (memory : ∀ p, scope.protected p → 0x80000000 ≤ p.toNat ∧ p.toNat < 0x100000000)
    (owned : ∀ a ∈ events, CallAccess scope (memoryEvent a))
    (shaCert : ∀ (m : Machine), DecodeProfile m → ∀ {off : Nat} {i : Instruction},
      Crypto.RISCV64.decodeAt off = some i → SHAImageDecodeAt m off ∧ validOperands i.op = true) :
    SHASailStep (shaAddress base) config current :=
  shaSailStep_of_linked_fetch board text.shaLoaded text.shaExec placement.sha placement.shaAligned
    checked memory owned shaCert

/-- Lift a scheduled path using only ordinary placement and preserved code,
the legacy borrow trace, and the compiled local-body family. Every local or
nested SHA instruction is recalculated by Sail from its fetched bytes. -/
theorem ScheduledExecution.placed_from_text {base : Addr} {config : Machine}
    {P : Addr → Prop} {env : MemorySchedule P} {tick : Nat} {s out : CPU}
    {events : List (List Access)} (path : ScheduledExecution base env tick s events out)
    (board : ScalarBoard config) (text : LinkedSailText base s)
    (placement : LinkedSailPlacement base) (stable : KeepsLinkedText base env)
    (scope : BorrowScope)
    (memory : ∀ p, scope.protected p → 0x80000000 ≤ p.toNat ∧ p.toNat < 0x100000000)
    (owned : ∀ ev ∈ events, ∀ a ∈ ev, CallAccess scope (memoryEvent a))
    (otherDecoders : LinkedOtherDecoders base config)
    (shaCert : ∀ (m : Machine), DecodeProfile m → ∀ {off : Nat} {i : Instruction},
      Crypto.RISCV64.decodeAt off = some i → SHAImageDecodeAt m off ∧ validOperands i.op = true) :
    PlacedSchedule base config env tick s events out := by
  induction path with
  | nil tick s => exact .nil tick s
  | @cons tick s next out event events head tail ih =>
    have resumed := text.resume stable tick
    have tailRun := ih (resumed.step head)
      (fun ev found => owned ev (List.mem_cons_of_mem _ found))
    cases head with
    | hmac routine fetched enabled =>
      exact .localStep routine fetched enabled
        (placedLocalStep board resumed placement otherDecoders routine fetched enabled memory
          (owned _ List.mem_cons_self)) tailRun
    | sha checked =>
      exact .sha checked (placedSHAStep board resumed placement checked memory
        (owned _ List.mem_cons_self) shaCert) tailRun

/-- Sail machine and linker facts for a symbolic invocation. These facts refer
only to its initial state, borrowed addresses, and environment schedule. -/
structure SailCallPlacement (base : Addr) (scope : BorrowScope) (s : CPU)
    (env : MemorySchedule scope.protected) where
  machine : Machine
  view : StateAgrees machine s
  board : ScalarBoard machine
  text : LinkedSailText base s
  placement : LinkedSailPlacement base
  stable : KeepsLinkedText base env
  dataRAM : ∀ p, scope.protected p → 0x80000000 ≤ p.toNat ∧ p.toNat < 0x100000000

end Crypto.HMACSHA256.RISCV64
