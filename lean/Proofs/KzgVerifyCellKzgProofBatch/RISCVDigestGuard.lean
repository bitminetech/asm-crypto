import Proofs.KzgVerifyCellKzgProofBatch.RISCVDigestSerial
import Proofs.BlsHashToG2Point.RISCVRecover
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 20000

namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Digest
open Crypto.Kzg.CellChallenge.RISCV64

open Crypto.Baseline Crypto.RISCV64.SailPort
open Crypto.RISCV64 (Addr Reg CPU Access BorrowAgreement MemorySchedule TimingProfile memoryEvent accessTrace callCode)
open Crypto.Poly1305.RISCV64 (Op Replay)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Kzg.FrFromDigest.RISCV64 (encode)


open Crypto.Kzg.ComputeChallenge (Delegated)
open Crypto.BlsFp6Mul.RISCV64 (view restrictMem view_mem restricted_read restricted_write)
open Crypto.Kzg.ComputeCells.RISCV64 (Readable)

variable {outer : BorrowScope}


open Crypto.BlsHashToG2Point.RISCV64.Stages (recover exclusive_cell)
variable {image : Image} {base : Addr}
open Crypto.Kzg.CellChallenge.RISCV64.Qualified
open Crypto.Kzg.Challenge.RISCV64 (restore_replay outer_segment)
open Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64.HashEntry (guard_scope)
open Crypto.Poly1305.RISCV64 (execute)
variable {c : Enough image base} (env : EntryContext c outer)
private theorem serial_eq {a b : CPU} {ops : List Op} {events : List (List Access)}
    (h : Replay prefixBytes base a ops events b) : b = execute ops a := by
  induction h with
  | nil => rfl
  | step _ _ _ ih => exact ih

theorem guard (schedule : MemorySchedule outer.protected) (tick : Nat) {m : Machine} {x : CPU}
    (board : ScalarBoard m) (state : StateAgrees m x)
    (agree : BorrowAgreement outer.protected env.source x) :
    ∃ a : Ambient c.body outer, a.source = guarded env.source ∧ a.schedule = schedule ∧
      a.firstTick = tick + c.head.length ∧ ScalarRun schedule tick m x c.head a.machine a.first ∧
      SystemRegistersAgree m a.machine := by
  have path : Replay prefixBytes base c.cpu checkOps c.head (guarded c.cpu) := by
    unfold guarded; exact prefix_run c.pc c.code c.grants c.reads
  obtain ⟨restored,serial,seen,_⟩ := restore_replay path env.source env.seen
  have orig : restored = guarded env.source := by unfold guarded; exact serial_eq serial
  subst restored
  have perm := c.permissions
  rw [← guard_scope c] at perm
  have allowed := path.borrowed_accesses perm
  have access := fun e hit a ha => env.wide.widen (allowed e hit a ha)
  obtain ⟨m,s,run,state,sys,eq⟩ := outer_segment serial outer access schedule tick
    agree env.rom env.place (fun i hi => env.wide.protects _ (env.code i hi))
    env.ram (by decide +kernel) (fun machine i profile wi => guard_sail_decode machine profile i wi)
    board state
  exact ⟨⟨env.wide,guarded env.source,seen,schedule,tick + c.head.length,s,eq,m,
    board.of_system sys,state,env.placement,env.ram⟩,rfl,rfl,rfl,run,sys⟩

structure Certified (events : List (List Access)) (serial : CPU) : Prop where
  body : ∃ tail, events = c.head ++ tail ∧ Mounted c.body outer (guarded env.source) tail serial
  value : c.Result (view c.scope serial)
  keeps : ∀ p, outer.protected p → ¬c.scope.exclusive p → serial.mem.cells p = env.source.mem.cells p
  permissions : serial.mem.perm = env.source.mem.perm

theorem certify :
    ∃ serial tail, Trace c.body tail ∧ Certified env (c.head ++ tail) serial ∧
      (c.head ++ tail).length ≤ 15 + instructionBound c.args ∧
      ∀ e ∈ c.head ++ tail, ∀ a ∈ e, CallAccess outer (memoryEvent a) := by
  obtain ⟨a,source,_⟩ := guard env env.schedule 0 env.board env.initial (.refl _ _)
  obtain ⟨tail,serial,ready⟩ := mount a
  rw [source] at ready
  obtain ⟨_,log,tr,_,bound,_,allowed⟩ := env.execute
  have eq := trace_public (a := c.body) (b := c.body)
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ ready.trace tr
  subst log
  refine ⟨serial,tail,ready.trace,⟨⟨tail,rfl,ready⟩,Enough.result ready.result,?_,?_⟩,bound,allowed⟩
  · intro p _ miss
    rw [ready.keeps p miss,(guard_ready env.source).memory]
  · rw [ready.permissions,(guard_ready env.source).memory]

#print axioms guard
#print axioms certify
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Digest
