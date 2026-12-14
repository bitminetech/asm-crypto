import Proofs.BlsFp12CyclotomicPow.RISCVWrapperSail
import Proofs.BlsFp12CyclotomicSquareStandard.RISCVFullPath
import Proofs.BlsFp12MulStandard.RISCVFullPath

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

namespace Crypto.BlsFp12CyclotomicPow.RISCV64

open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.RISCV64 (CPU Addr Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.RISCV64 (within_scope)
open Crypto.ARM64.Imported (canExec_cells_eq read8_of_cell)

def squareAnchor (s : CPU) : CPU := {s with pc := s.pc + BitVec.ofInt 64 riscvSquareDelta}
def multiplyAnchor (s : CPU) : CPU := {s with pc := s.pc + BitVec.ofInt 64 riscvMultiplyDelta}

def untouched : List Crypto.RISCV64.Reg := [3,4,8,21,22,23,24,25,26,27]

def Fixed (s t : CPU) : Prop := ∀ r ∈ untouched, t.reg r = s.reg r

inductive Path (start : CPU) : CPU → List (List Access) → CPU → Prop where
  | nil (s : CPU) : Path start s [] s
  | wrapper {s mid out : CPU} {head rest : List (List Access)}
      (code : LinkedCodeLoaded start.pc s.mem)
      (exec : s.mem.canExec start.pc (byteLength riscvInstructions + 2) = true)
      (front : LinkedReplay start.pc s head mid) (tail : Path start mid rest out) :
      Path start s (head ++ rest) out
  | square {child s mid out : CPU} {head rest : List (List Access)}
      (atChild : child.pc = (squareAnchor start).pc)
      (code : BlsFp12CyclotomicSquareStandard.RISCV64.Mapped child s)
      (front : BlsFp12CyclotomicSquareStandard.RISCV64.FullPath child s head mid)
      (kept : Fixed s mid) (tail : Path start mid rest out) : Path start s (head ++ rest) out
  | multiply {child s mid out : CPU} {head rest : List (List Access)}
      (atChild : child.pc = (multiplyAnchor start).pc)
      (code : BlsFp12MulStandard.RISCV64.Mapped child s)
      (front : BlsFp12MulStandard.RISCV64.FullPath child s head mid)
      (kept : Fixed s mid) (tail : Path start mid rest out) : Path start s (head ++ rest) out

theorem Path.append {start s mid out : CPU} {head tail : List (List Access)}
    (front : Path start s head mid) (back : Path start mid tail out) :
    Path start s (head ++ tail) out := by
  induction front with
  | nil => exact back
  | wrapper code exec path _ ih => simpa only [List.append_assoc] using Path.wrapper code exec path (ih back)
  | square pc code path keep _ ih => simpa only [List.append_assoc] using Path.square pc code path keep (ih back)
  | multiply pc code path keep _ ih => simpa only [List.append_assoc] using Path.multiply pc code path keep (ih back)

theorem LinkedReplay.permissions {base : Addr} {s out : CPU} {events : List (List Access)}
    (run : LinkedReplay base s events out) (p : Addr) : out.mem.perm p = s.mem.perm p := by
  induction run with
  | nil => rfl
  | @step s _ op _ _ _ _ ih => exact ih.trans (op.permissions s p)

private theorem scalar_permissions {bytes : List (Array UInt8)} {base : Addr} {s out : CPU}
    {events : List (List Access)} (run : Crypto.P256.ModAdd.RISCV64.Linked.Replay bytes base s events out)
    (p : Addr) : out.mem.perm p = s.mem.perm p := by
  induction run with
  | nil => rfl
  | @step s _ op _ _ _ _ ih => exact ih.trans (op.permissions s p)

theorem square_permissions {start s out : CPU} {events : List (List Access)}
    (run : BlsFp12CyclotomicSquareStandard.RISCV64.FullPath start s events out) (p : Addr) :
    out.mem.perm p = s.mem.perm p := by
  induction run with
  | nil => rfl
  | segment head => exact scalar_permissions head p
  | append _ _ ih jh => exact jh.trans ih

theorem multiply_permissions {start s out : CPU} {events : List (List Access)}
    (run : BlsFp12MulStandard.RISCV64.FullPath start s events out) (p : Addr) :
    out.mem.perm p = s.mem.perm p := by
  induction run with
  | nil => rfl
  | segment head => exact scalar_permissions head p
  | append _ _ ih jh => exact jh.trans ih

theorem Path.permissions {start s out : CPU} {events : List (List Access)}
    (run : Path start s events out) (p : Addr) : out.mem.perm p = s.mem.perm p := by
  induction run with
  | nil => rfl
  | wrapper _ _ head _ ih => exact ih.trans (head.permissions p)
  | square _ _ head _ _ ih => exact ih.trans (square_permissions head p)
  | multiply _ _ head _ _ ih => exact ih.trans (multiply_permissions head p)

theorem Op.granted (op : Op) (s : CPU) (access : Access) (h : access.permitted s.mem = true) :
    access.permitted (op.step s).mem = true := by
  cases op with
  | core poly => exact Crypto.AES128CTR.RISCV64.Op.permitted_after (.core poly) s access h
  | shiftRight => exact h
  | branchNegative | branchNonnegative => simp only [Op.step]; split <;> exact h

theorem LinkedReplay.granted {base : Addr} {s out : CPU} {events : List (List Access)}
    (run : LinkedReplay base s events out) (access : Access) (h : access.permitted s.mem = true) :
    access.permitted out.mem = true := by
  induction run with
  | nil => exact h
  | @step s _ op _ _ _ _ ih => exact ih (op.granted s access h)

private theorem scalar_grant {bytes : List (Array UInt8)} {addr : Addr} {curr out : CPU}
    {events : List (List Access)} (segment : Crypto.P256.ModAdd.RISCV64.Linked.Replay bytes addr curr events out)
    (a : Access) (granted : a.permitted curr.mem = true) : a.permitted out.mem = true := by
  induction segment with
  | nil => exact granted
  | step _ _ _ ih => exact ih (Crypto.AES128CTR.RISCV64.Op.permitted_after _ _ a granted)

theorem square_granted {start s out : CPU} {events : List (List Access)}
    (run : BlsFp12CyclotomicSquareStandard.RISCV64.FullPath start s events out)
    (a : Access) (granted : a.permitted s.mem = true) : a.permitted out.mem = true := by
  induction run with
  | nil => exact granted
  | segment head => exact scalar_grant head a granted
  | append _ _ ih jh => exact jh (ih granted)

theorem square_borrowed {start s out : CPU} {events : List (List Access)}
    (run : BlsFp12CyclotomicSquareStandard.RISCV64.FullPath start s events out) {scope : BorrowScope}
    (permissions : Crypto.HMACSHA256.RISCV64.ScopedPermissions scope s.mem) :
    ∀ e ∈ events, ∀ a ∈ e, CallAccess scope (memoryEvent a) := by
  induction run with
  | nil => simp
  | segment head => exact head.borrowed_accesses permissions
  | append head _ ih jh =>
    intro e he a ha
    exact (List.mem_append.mp he).elim (fun l => ih permissions e l a ha)
      (fun r => jh (permissions.preserved (square_permissions head)) e r a ha)

theorem multiply_granted {start s out : CPU} {events : List (List Access)}
    (run : BlsFp12MulStandard.RISCV64.FullPath start s events out)
    (a : Access) (granted : a.permitted s.mem = true) : a.permitted out.mem = true := by
  induction run with
  | nil => exact granted
  | segment head => exact scalar_grant head a granted
  | append _ _ ih jh => exact jh (ih granted)

theorem multiply_borrowed {start s out : CPU} {events : List (List Access)}
    (run : BlsFp12MulStandard.RISCV64.FullPath start s events out) {scope : BorrowScope}
    (permissions : Crypto.HMACSHA256.RISCV64.ScopedPermissions scope s.mem) :
    ∀ e ∈ events, ∀ a ∈ e, CallAccess scope (memoryEvent a) := by
  induction run with
  | nil => simp
  | segment head => exact head.borrowed_accesses permissions
  | append head _ ih jh =>
    intro e he a ha
    exact (List.mem_append.mp he).elim (fun l => ih permissions e l a ha)
      (fun r => jh (permissions.preserved (multiply_permissions head)) e r a ha)

theorem Path.granted {start s out : CPU} {events : List (List Access)}
    (run : Path start s events out) (access : Access) (h : access.permitted s.mem = true) :
    access.permitted out.mem = true := by
  induction run with
  | nil => exact h
  | wrapper _ _ head _ ih => exact ih (head.granted access h)
  | square _ _ head _ _ ih => exact ih (square_granted head access h)
  | multiply _ _ head _ _ ih => exact ih (multiply_granted head access h)

theorem Path.borrowed_accesses {start s out : CPU} {events : List (List Access)}
    (run : Path start s events out) {scope : BorrowScope}
    (permissions : Crypto.HMACSHA256.RISCV64.ScopedPermissions scope s.mem) :
    ∀ e ∈ events, ∀ a ∈ e, CallAccess scope (memoryEvent a) := by
  induction run with
  | nil => simp
  | wrapper _ _ path _ ih =>
    intro e hit
    rcases List.mem_append.mp hit with h | h
    · exact path.borrowed_accesses permissions e h
    · exact ih (permissions.preserved path.permissions) e h
  | square _ _ path _ _ ih =>
    intro e hit
    rcases List.mem_append.mp hit with h | h
    · exact square_borrowed path permissions e h
    · exact ih (permissions.preserved (square_permissions path)) e h
  | multiply _ _ path _ _ ih =>
    intro e hit
    rcases List.mem_append.mp hit with h | h
    · exact multiply_borrowed path permissions e h
    · exact ih (permissions.preserved (multiply_permissions path)) e h

open Crypto.P256.ModAdd.RISCV64.Linked (SailRun Replay Loaded CheckedSailImage)
open Crypto.ARM64.Imported (allPerm_true_iff)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)

structure ImageMap {ι : Type} (bytes : ι → List (Array UInt8)) (address : ι → Addr) (s : CPU) : Prop where
  code : ∀ i, Loaded (bytes i) (address i) s.mem
  exec : ∀ i, s.mem.canExec (address i) (byteLength (bytes i) + 2) = true

structure ImagePlacement {ι : Type} (bytes : ι → List (Array UInt8)) (address : ι → Addr)
    (scope : BorrowScope) : Prop where
  held : ∀ i j, j < byteLength (bytes i) + 2 → scope.protected (address i + BitVec.ofNat 64 j)
  window : ∀ i, RAMWindow (address i) (byteLength (bytes i) + 2)

inductive Segments {ι : Type} (bytes : ι → List (Array UInt8)) (address : ι → Addr) :
    CPU → List (List Access) → CPU → Prop where
  | nil (s) : Segments bytes address s [] s
  | step {i s t events} (cert : CheckedSailImage (bytes i))
      (path : Replay (bytes i) (address i) s events t) : Segments bytes address s events t
  | append {s t u x y} (first : Segments bytes address s x t)
      (last : Segments bytes address t y u) : Segments bytes address s (x ++ y) u

section
variable {ι : Type} {bytes : ι → List (Array UInt8)} {address : ι → Addr}

private theorem ImageMap.advance {s t : CPU} {code : List (Array UInt8)} {base : Addr}
    {events : List (List Access)} (im : ImageMap bytes address s)
    (segment : Replay code base s events t) : ImageMap bytes address t := by
  induction segment with
  | nil => exact im
  | @step s _ op _ _ granted _ ih =>
    apply ih
    refine ⟨?_, ?_⟩
    · intro i j valid
      let p := address i + BitVec.ofNat 64 j
      have exec : (s.mem.perm p).x = true := (allPerm_true_iff _ _ _ _).mp (im.exec i) j (by omega)
      have keep := op.protected_cell s p granted (by simp [exec])
      exact (congrArg UInt8.ofBitVec (read8_of_cell _ keep)).trans (im.code i j valid)
    · intro i
      simp only [Arm64.Memory.canExec, allPerm_eq_of_perm (op.permissions s) (·.x)]
      exact im.exec i

private theorem sail_append {scope : BorrowScope} {env : MemorySchedule scope.protected}
    {tick : Nat} {m n k : Machine} {s t u : CPU} {x y : List (List Access)}
    (one : Crypto.P256.ModAdd.RISCV64.Linked.SailRun env tick m s x n t)
    (two : Crypto.P256.ModAdd.RISCV64.Linked.SailRun env (tick + x.length) n t y k u) :
    Crypto.P256.ModAdd.RISCV64.Linked.SailRun env tick m s (x ++ y) k u := by
  induction one with
  | nil => exact two
  | @cons tick m next final s out op ast events decoded projection executed _ ih =>
    have rest : Crypto.P256.ModAdd.RISCV64.Linked.SailRun env (tick + 1 + events.length) final out y k u := by
      simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm events.length 1] using two
    exact .cons decoded projection executed (ih rest)

private theorem Segments.scheduled {s t : CPU} {events : List (List Access)}
    (run : Segments bytes address s events t) {scope : BorrowScope}
    (place : ImagePlacement bytes address scope)
    (ram : ∀ p, scope.protected p → RAMWindow p 1)
    (env : MemorySchedule scope.protected) (tick : Nat) (im : ImageMap bytes address s)
    {initial : CPU} (agree : BorrowAgreement scope.protected s initial)
    (borrowed : ∀ e ∈ events, ∀ a ∈ e, CallAccess scope (memoryEvent a))
    {machine : Machine} (board : ScalarBoard machine) (state : StateAgrees machine initial) :
    ∃ final out, Crypto.P256.ModAdd.RISCV64.Linked.SailRun env tick machine initial events final out ∧ StateAgrees final out ∧
      SystemRegistersAgree machine final ∧ BorrowAgreement scope.protected t out ∧ ImageMap bytes address t := by
  induction run generalizing tick machine initial with
  | nil => exact ⟨machine, initial, .nil _ _ _, state, fun _ _ => rfl, agree, im⟩
  | @step i s t events checked path =>
    have held := place.held i
    obtain ⟨out, scheduled, related⟩ := path.scheduled env tick agree
      (fun e he a ha => within_scope (borrowed e he a ha)) (fun j h => held j (by omega))
    have code : ScheduledCode env (bytes i) (address i) initial := by
      refine ⟨?_, ⟨place.window i, ?_, checked.packed⟩, fun off fits => held off (by omega), ?_⟩
      · intro j fits
        have same := agree.memory _ (held j (by omega))
        exact (congrArg UInt8.ofBitVec (read8_of_cell _ same.symm)).trans (im.code i j fits)
      · have same (j : Nat) (fits : j < byteLength (bytes i) + 2) := agree.memory _ (held j fits)
        exact (canExec_cells_eq _ _ _ _ same).symm.trans (im.exec i)
      · intro pos cpu exec
        have same (j : Nat) (fits : j < byteLength (bytes i) + 2) := env.preserves pos cpu _ (held j fits)
        exact (canExec_cells_eq _ _ _ _ same).symm.trans exec
    obtain ⟨m, retired, matchesOut, stable⟩ := scheduled.to_sail checked code ram borrowed board state
    exact ⟨m, out, retired, matchesOut, stable, related, im.advance path⟩
  | @append s mid t x y _ _ left right =>
    obtain ⟨m, now, pathA, stateA, systemA, relatedA, mapA⟩ := left tick im agree
      (fun e he => borrowed e (List.mem_append_left _ he)) board state
    obtain ⟨n, out, pathB, stateB, systemB, relatedB, mapB⟩ := right (tick + x.length) mapA relatedA
      (fun e he => borrowed e (List.mem_append_right _ he)) (board.of_system systemA) stateA
    exact ⟨n, out, sail_append pathA pathB, stateB, systemA.trans systemB, relatedB, mapB⟩

end

private theorem square_segments {start s t : CPU} {events : List (List Access)}
    (run : BlsFp12CyclotomicSquareStandard.RISCV64.FullPath start s events t) :
    Segments BlsFp12CyclotomicSquareStandard.RISCV64.Image.bytes (BlsFp12CyclotomicSquareStandard.RISCV64.Image.address start) s events t := by
  induction run with
  | nil => exact .nil _
  | @segment i _ _ _ head => exact .step (i := i) BlsFp12CyclotomicSquareStandard.RISCV64.Image.verified head
  | append _ _ first last => exact .append first last

private theorem multiply_segments {start s t : CPU} {events : List (List Access)}
    (run : BlsFp12MulStandard.RISCV64.FullPath start s events t) :
    Segments BlsFp12MulStandard.RISCV64.Image.bytes (BlsFp12MulStandard.RISCV64.Image.address start) s events t := by
  induction run with
  | nil => exact .nil _
  | @segment i _ _ _ head => exact .step (i := i) BlsFp12MulStandard.RISCV64.Image.verified head
  | append _ _ first last => exact .append first last

structure Placement (start : CPU) (scope : BorrowScope) where
  wrapperHeld : ∀ j < byteLength riscvInstructions + 2, scope.protected (start.pc + BitVec.ofNat 64 j)
  wrapperRAM : RAMWindow start.pc (byteLength riscvInstructions + 2)
  packed : ∀ chunk ∈ riscvInstructions, ChunkPacked chunk
  squareHeld : ∀ child : CPU, child.pc = (squareAnchor start).pc →
    ImagePlacement BlsFp12CyclotomicSquareStandard.RISCV64.Image.bytes (BlsFp12CyclotomicSquareStandard.RISCV64.Image.address child) scope
  multiplyHeld : ∀ child : CPU, child.pc = (multiplyAnchor start).pc →
    ImagePlacement BlsFp12MulStandard.RISCV64.Image.bytes (BlsFp12MulStandard.RISCV64.Image.address child) scope
  data : ∀ p, scope.protected p → RAMWindow p 1

inductive SailPath (start : CPU) {scope : BorrowScope} (env : MemorySchedule scope.protected) :
    Nat → Machine → CPU → List (List Access) → Machine → CPU → Prop where
  | nil (tick : Nat) (m : Machine) (s : CPU) : SailPath start env tick m s [] m s
  | wrapper {tick : Nat} {m n final : Machine} {s mid out : CPU} {head rest : List (List Access)}
      (front : SailRun env tick m s head n mid)
      (tail : SailPath start env (tick + head.length) n mid rest final out) :
      SailPath start env tick m s (head ++ rest) final out
  | square {tick : Nat} {m n final : Machine} {s mid out : CPU} {head rest : List (List Access)}
      (front : Crypto.P256.ModAdd.RISCV64.Linked.SailRun env tick m s head n mid)
      (tail : SailPath start env (tick + head.length) n mid rest final out) :
      SailPath start env tick m s (head ++ rest) final out
  | multiply {tick : Nat} {m n final : Machine} {s mid out : CPU} {head rest : List (List Access)}
      (front : Crypto.P256.ModAdd.RISCV64.Linked.SailRun env tick m s head n mid)
      (tail : SailPath start env (tick + head.length) n mid rest final out) :
      SailPath start env tick m s (head ++ rest) final out

private theorem wrapper_context {start s t : CPU} {scope : BorrowScope} (placement : Placement start scope)
    (agree : BorrowAgreement scope.protected s t)
    (loaded : LinkedCodeLoaded start.pc s.mem)
    (exec : s.mem.canExec start.pc (byteLength riscvInstructions + 2) = true) :
    LinkedCodeLoaded start.pc t.mem ∧ ChunkCodePlacement riscvInstructions start.pc t.mem := by
  have cells (i : Nat) (hi : i < byteLength riscvInstructions + 2) :=
    agree.memory _ (placement.wrapperHeld i hi)
  refine ⟨⟨?_, ?_⟩, ⟨placement.wrapperRAM, (canExec_cells_eq _ _ _ _ cells).symm.trans exec, placement.packed⟩⟩
  · intro i hi
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ (cells i (by omega)).symm)).trans (loaded.bytes i hi)
  · intro i hi
    have same := cells i (by omega)
    simp only [Arm64.Memory.perm, ← same]
    exact loaded.readOnly i hi

theorem Path.sail {start s serial scheduled : CPU} {events : List (List Access)} (call : Path start s events serial)
    {scope : BorrowScope} (placement : Placement start scope) (env : MemorySchedule scope.protected)
    (tick : Nat) (agree : BorrowAgreement scope.protected s scheduled)
    (rights : ∀ e ∈ events, ∀ a ∈ e, CallAccess scope (memoryEvent a))
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m scheduled) :
    ∃ final out, SailPath start env tick m scheduled events final out ∧ StateAgrees final out ∧
      SystemRegistersAgree m final ∧ BorrowAgreement scope.protected serial out := by
  induction call generalizing tick scheduled m with
  | nil => exact ⟨m, scheduled, .nil _ _ _, view, fun _ _ => rfl, agree⟩
  | @wrapper s mid out head rest loaded exec run _ ih =>
    have first (e : List Access) (he : e ∈ head) := rights e (List.mem_append_left _ he)
    have other (e : List Access) (he : e ∈ rest) := rights e (List.mem_append_right _ he)
    obtain ⟨actual, lifted, agreeMid⟩ := run.scheduled env tick agree
      (fun e he a ha => within_scope (first e he a ha)) (fun i h => placement.wrapperHeld i (by omega))
    obtain ⟨newLoaded, newCode⟩ := wrapper_context placement agree loaded exec
    obtain ⟨firstMachine, firstRun, firstView, firstSystem⟩ :=
      scheduled_transfer_preserves_system lifted newLoaded newCode placement.wrapperHeld placement.data first board view
    obtain ⟨lastMachine, result, lastRun, lastView, lastSystem, lastAgree⟩ :=
      ih (tick + head.length) agreeMid other (board.of_system firstSystem) firstView
    exact ⟨lastMachine, result, .wrapper firstRun lastRun, lastView, firstSystem.trans lastSystem, lastAgree⟩
  | @square child s mid out head rest pc loaded run _ _ ih =>
    have holds := placement.squareHeld child pc
    have first (e : List Access) (he : e ∈ head) := rights e (List.mem_append_left _ he)
    have other (e : List Access) (he : e ∈ rest) := rights e (List.mem_append_right _ he)
    obtain ⟨firstMachine, actual, firstRun, firstView, firstSystem, agreeMid, _⟩ :=
      (square_segments run).scheduled holds placement.data env tick ⟨loaded.code, loaded.exec⟩ agree first board view
    obtain ⟨lastMachine, result, lastRun, lastView, lastSystem, lastAgree⟩ :=
      ih (tick + head.length) agreeMid other (board.of_system firstSystem) firstView
    exact ⟨lastMachine, result, .square firstRun lastRun, lastView, firstSystem.trans lastSystem, lastAgree⟩
  | @multiply child s mid out head rest pc loaded run _ _ ih =>
    have holds := placement.multiplyHeld child pc
    have first (e : List Access) (he : e ∈ head) := rights e (List.mem_append_left _ he)
    have other (e : List Access) (he : e ∈ rest) := rights e (List.mem_append_right _ he)
    obtain ⟨firstMachine, actual, firstRun, firstView, firstSystem, agreeMid, _⟩ :=
      (multiply_segments run).scheduled holds placement.data env tick ⟨loaded.code, loaded.exec⟩ agree first board view
    obtain ⟨lastMachine, result, lastRun, lastView, lastSystem, lastAgree⟩ :=
      ih (tick + head.length) agreeMid other (board.of_system firstSystem) firstView
    exact ⟨lastMachine, result, .multiply firstRun lastRun, lastView, firstSystem.trans lastSystem, lastAgree⟩

end Crypto.BlsFp12CyclotomicPow.RISCV64
