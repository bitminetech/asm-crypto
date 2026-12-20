import Proofs.KzgVerifyBlobKzgProof.RISCVHashLift
import Proofs.KzgVerifyImpl.RISCVSchedule

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.Challenge.RISCV64

open Crypto.Baseline Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.BlsClearCofactor.RISCV64 (Ambient Live Trace Permits)
open Crypto.Kzg.VerifyImpl.RISCV64.Stages (Grants Allowed Log Scheduled Realized)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents nativeRights)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions permitted_access_borrow within_scope
  shaInstructionEvents sha_events_flatten)
open private sha_events_count from Proofs.HMACSHA256.RISCV64ShaTrace

variable {sc : BorrowScope} {base top : Addr} {s t a : CPU} {e : List (List Access)}
  {ctx : Ambient sc} {m : Machine} {code : List Instruction}

theorem sha_access (path : ImageExecution base s code t) (ok : PermittedPath base s code)
    (rights : ScopedPermissions sc s.mem) : Permits sc (shaInstructionEvents code s) := by
  induction path with
  | nil => simp [Permits,shaInstructionEvents]
  | @cons s t i rest decoded last tail ih =>
    cases ok with
    | cons _ allowed later =>
      intro row hit op hop
      rw [shaInstructionEvents] at hit
      rcases List.mem_cons.mp hit with rfl | next
      · exact permitted_access_borrow rights op (List.all_eq_true.mp allowed op hop)
      · exact ih later (rights.preserved
          (Crypto.BlsXmd.RISCV64.retained_op (Crypto.BlsXmd.RISCV64.lift (.scalar i)) s).perm) row next op hop

inductive ScheduledHash (ctx : Ambient sc) : Nat → Machine → CPU → List (List Access) → Machine → CPU → Prop where
  | regular {i m a e n b} (run : Crypto.Kzg.VerifyImpl.RISCV64.Stages.Scheduled ctx i m a (nativeEvents e) n b) :
      ScheduledHash ctx i m a e n b
  | sha {i m a e n b cost}
      (run : runScheduled ctx.schedule unitTiming i m a (List.length e) = some (n,b,List.flatten e,cost)) :
      ScheduledHash ctx i m a e n b
  | append {i m a e n b f k c} (left : ScheduledHash ctx i m a e n b)
      (right : ScheduledHash ctx (i+e.length) n b f k c) : ScheduledHash ctx i m a (e++f) k c

theorem SerialPath.schedule (path : SerialPath s e t) (g : Grants sc top s)
    (ctx : Ambient sc) (tick : Nat) (now : Live sc m s a) :
    ∃ n b, ScheduledHash ctx tick m a e n b ∧ Live sc n t b ∧ SystemRegistersAgree m n ∧
      Allowed sc (nativeEvents e) := by
  induction path generalizing tick m a with
  | block walk =>
    obtain ⟨n,b,steps,endLive,sys,access⟩ := (Realized.regular (ctx := ctx) walk g).run tick now
    exact ⟨n,b,.regular steps,endLive,sys,access⟩
  | @hash base s t code run ok ready =>
    have rights := sha_access run ok g.permissions
    have foot : ∀ op ∈ accessTrace code s, op.Within sc.protected := by
      rw [← sha_events_flatten]
      intro op hit
      obtain ⟨row,hr,ho⟩ := List.mem_flatten.mp hit
      exact within_scope (rights row hr op ho)
    obtain ⟨n,b,steps,state,frame,sys⟩ := run_scheduled_sha run ok ready.returns ready.window
      ready.aligned ready.executable ready.data ready.boundary ctx.schedule unitTiming
      (fun j hj => g.permissions.read _ (ready.read j hj)) foot tick a now.agree now.board now.state
    rw [← sha_events_count code s,← sha_events_flatten] at steps
    exact ⟨n,b,.sha steps,⟨now.board.of_system sys,state,frame⟩,sys,nativeRights rights⟩
  | @append s t u e f left _ ih jh =>
    obtain ⟨n,b,first,mid,sys,rights⟩ := ih g tick now
    obtain ⟨d,c,last,fin,sys',access⟩ := jh (g.keep left.access.perms) (tick+e.length) mid
    refine ⟨d,c,.append first last,fin,sys.trans sys',?_⟩
    rw [nativeEvents,List.map_append]
    exact fun row hr => (List.mem_append.mp hr).elim (rights row) (access row)

#print axioms sha_access
#print axioms SerialPath.schedule

end Crypto.Kzg.Challenge.RISCV64
