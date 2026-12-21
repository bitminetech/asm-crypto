import Proofs.KzgVerifyCellKzgProofBatch.ARMHashExecution
open private final_result from Proofs.KzgCellChallenge.ARMFull
open private permitted_step from Proofs.KzgComputeCells.ARMReadable

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16384

namespace Crypto.Kzg.CellChallenge.ARM64.Qualified

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment lift_schedule)
open Crypto.BlsFp12Mul.ARM64 (view restore_linked_path)
open Crypto.HMACSHA256 (regionSlice_inside)

variable {image : Image} {base : Word} {c : Invocation image base}

open Crypto.Kzg.ComputeChallenge (Delegated)
open Crypto.Kzg.ComputeCells.ARM64 (linked_readable linked_permissions Holds Readable)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read restricted_write)

variable {outer : BorrowScope}


open Crypto.HMACSHA256.ARM64 (decodedEvents restoreCode)
open Crypto.BlsFp12Mul.ARM64 (view_scoped)

theorem serial_grants {I : Type} {program : I → Arm64.Program} {s t : State} {xs}
    (exec : LinkedExecution program s xs t) (p : Address) : Readable t.mem s.mem p := by
  induction exec with
  | nil => exact id
  | step allowed _ _ _ _ ih => exact ih.trans (permitted_step allowed _ p)

theorem hash_grants {s t : State} {xs} (h : HashExecution image base s xs t) (p : Address) :
    t.mem.perm p = s.mem.perm p ∧ Readable t.mem s.mem p := by
  cases h with
  | scalar _ r => exact ⟨r.keeps_permissions p,serial_grants r p⟩
  | fast _ head run =>
    have g := Crypto.Kzg.Challenge.ARM64.Accelerated.grants run p
    exact ⟨g.1.trans (head.keeps_permissions p),Readable.trans g.2 (serial_grants head p)⟩

structure Enough.SerialPath (c : Enough image base) (xs : List InstructionObservation) (out : State) : Prop where
  path : ∃ first head sha tail middle, xs = c.head ++ (head ++ sha) ++ tail ∧
    LinkedExecution (programs image base) c.cpu c.head first ∧
    HashExecution image (base + 64#64) first (head ++ sha) middle ∧
    LinkedExecution (programs image base) middle tail out

theorem Enough.serial_path (c : Enough image base) (wide : Delegated outer c.body.scope) :
    ∃ out events, Trace c.body events ∧ c.SerialPath (c.head ++ events) out ∧
      (c.head ++ events).length ≤ c.bound ∧ c.Result out ∧
      (∀ p, outer.protected p → ¬c.body.scope.exclusive p → out.mem.cells p = c.cpu.mem.cells p) ∧
      (∀ p, outer.protected p → Readable out.mem c.cpu.mem p) ∧
      (∀ p, outer.exclusive p → c.cpu.mem.canWrite p 1 = true → out.mem.canWrite p 1 = true) ∧
      ∀ e ∈ c.head ++ events, CallAccess outer (observedAccessEvent e) := by
  have seen : c.start = view c.body.scope c.cpu := by rw [c.borrow]; rfl
  have gate := c.front.linked
  have grants := view_scoped c.body.scope c.cpu.mem
  have access : ∀ e ∈ c.head, CallAccess c.body.scope (observedAccessEvent e) := by
    have g : Crypto.HMACSHA256.ARM64.ScopedPermissions c.body.scope c.start.mem := by
      rw [seen]; exact grants
    exact gate.borrowed_accesses g
  obtain ⟨origin, entered, proj, initialFrame⟩ := restore_linked_path gate c.cpu seen
  have accepted : framed c.body.cpu = view c.body.scope origin := c.passed.trans proj
  obtain ⟨transcript,hashed,head,sha,serialHash,hash,visible,outsideHash,start,headAccess⟩ :=
    hash_execution c.body wide origin accepted (entered.keeps_code (c.load .sha))
  obtain ⟨before, args, digest, returned⟩ := wrapper_runs_digest hash
  obtain ⟨small, path, result⟩ := finish_run returned
  have tailAccess := path.borrowed_accesses hash.call.rights
  obtain ⟨serial, ran, exactView, outsideTail⟩ := restore_linked_path path serialHash visible
  have frame : ∀ p, ¬c.body.scope.exclusive p → serial.mem.cells p = c.cpu.mem.cells p :=
    fun p outside => (outsideTail p outside).trans ((outsideHash p outside).trans (initialFrame p outside))
  rw [exactView] at result
  have final := final_result c result (fun p _ outside => frame p outside)
  refine ⟨serial, (((head ++ sha) ++ args) ++ digest) ++ decodedEvents (restoreCode 96#64) before,
    ⟨transcript, hashed, before, head, sha, args, digest, hash, returned, rfl⟩,
    ⟨origin,head,sha,_,serialHash,?_,entered,start,ran⟩,
    ?_,final,fun p _ => frame p,?_,?_,?_⟩
  · simp only [List.append_assoc]
  · rw [List.length_append, Enough.head, initial_count]
    exact Nat.add_le_add_left (whole_trace_count returned) _
  · intro p _
    exact (serial_grants ran p).trans ((hash_grants start p).2.trans (serial_grants entered p))
  · intro p _ write
    have same (q : Address) := (ran.keeps_permissions q).trans
      ((hash_grants start q).1.trans (entered.keeps_permissions q))
    simpa only [Arm64.Memory.canWrite,Arm64.Memory.allPerm,same] using write
  · intro e hit
    rcases List.mem_append.mp hit with early | later
    · exact wide.widen (access e early)
    rw [List.append_assoc (head ++ sha ++ args), List.append_assoc (head ++ sha)] at later
    rcases List.mem_append.mp later with startEvent | tailEvent
    · exact headAccess e startEvent
    · rw [← List.append_assoc] at tailEvent
      exact wide.widen (tailAccess e tailEvent)


#print axioms serial_grants
#print axioms hash_grants
#print axioms Enough.serial_path
end Crypto.Kzg.CellChallenge.ARM64.Qualified
