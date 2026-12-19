import Proofs.Secp256k1Sign.RISCVScope

namespace Crypto.Secp256k1.Sign.RISCV64

open Crypto.RISCV64 (CPU Addr Access MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.HMACSHA256.RISCV64
open Crypto.Keccak256 (byteLength)
open PointAdd.RISCV64 (fieldImage)
set_option maxRecDepth 26000
set_option maxHeartbeats 3600000

open Crypto.RISCV64.Linked (Scheduled Images)

def KeepsText (scope : BorrowScope) (s t : CPU) : Prop :=
  ∀ p, scope.protected p → ((s.mem.perm p).w && !(s.mem.perm p).x) = false →
    t.mem.cells p = s.mem.cells p

variable {scope : BorrowScope} {env : MemorySchedule scope.protected}
  {k : Nat} {s t u : CPU} {ev : List (List Access)} {base : Addr}

theorem KeepsText.trans (a : KeepsText scope s u) (b : KeepsText scope u t) :
    KeepsText scope s t := by
  intro p hp ro
  have eq := a p hp ro
  exact (b p hp (by simpa only [Arm64.Memory.perm,eq] using ro)).trans eq

theorem KeepsText.step (h : ∀ p, (((env.advance k s).perm p).w && !((env.advance k s).perm p).x) = false →
    u.mem.cells p = (env.advance k s).cells p) :
    KeepsText scope s u := by
  intro p hp ro
  have eq := env.preserves k s p hp
  exact (h p (by simpa only [Arm64.Memory.perm,← eq] using ro)).trans eq.symm

private theorem linked_text {I : Type} {imgs : Images I}
    (h : Scheduled imgs env k s ev t) : KeepsText scope s t := by
  induction h with
  | nil => exact fun _ _ _ => rfl
  | @step k s t r op events _ grant _ ih =>
    exact (KeepsText.step (env := env) (k := k) (s := s)
      (fun p => op.protected_cell _ p grant)).trans ih

private theorem field_text {bytes addr}
    (h : Crypto.P256.ModAdd.RISCV64.Linked.Scheduled bytes addr env k s ev t) :
    KeepsText scope s t := by
  induction h with
  | nil => exact fun _ _ _ => rfl
  | @step k s t op events _ grant _ ih =>
    exact (KeepsText.step (env := env) (k := k) (s := s)
      (fun p => op.protected_cell _ p grant)).trans ih

private theorem digest_text (h : ScheduledExecution base env k s ev t) : KeepsText scope s t := by
  induction h with
  | nil => exact fun _ _ _ => rfl
  | @cons k s next t event events head _ ih =>
    exact (KeepsText.step (env := env) (k := k) (s := s) head.protected).trans ih

theorem Interleaved.keeps_text (h : Interleaved base env k s ev t) : KeepsText scope s t := by
  induction h with
  | empty => exact fun _ _ _ => rfl
  | parent run | product run | inverse run => exact linked_text run
  | field _ run => exact field_text run
  | digest _ run => exact digest_text run
  | join _ _ a b => exact a.trans b

end Crypto.Secp256k1.Sign.RISCV64
