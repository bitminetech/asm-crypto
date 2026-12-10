import Proofs.BlsFpSqrt.RISCVStandardPaired
namespace Crypto.BlsFpSqrt.RISCV64.Standard
set_option maxRecDepth 16000
set_option maxHeartbeats 4500000
open Crypto.RISCV64 (Addr CPU Access memoryEvent)
open Crypto.Poly1305.RISCV64 (Op Replay observations)

def isWrite : Access → Bool
  | .write .. => true
  | _ => false

def readOnly (op : Op) : Prop := ∀ s : CPU, (op.accesses s).all (fun a => !isWrite a) = true

theorem replay_read_only {base : Addr} {bytes : List (Array UInt8)} {s t : CPU} {ops : List Op}
    {events : List (List Access)} (walk : Replay bytes base s ops events t)
    (allowed : ∀ op ∈ ops, readOnly op) :
    ∀ e ∈ events, ∀ a ∈ e, ∀ p, ¬(memoryEvent a).writes p := by
  induction walk with
  | nil => simp
  | @step before out op rest events fetched granted later ih =>
    intro e hit a member p wrote
    rcases List.mem_cons.mp hit with first | restHit
    · subst e
      have okay := List.all_eq_true.mp (allowed op List.mem_cons_self before) a member
      cases a <;> simp [memoryEvent, isWrite] at okay wrote
    · exact ih (fun x h => allowed x (List.mem_cons_of_mem _ h)) e restHit a member p wrote

theorem decision_read_only : ∀ op ∈ decisionProgram, readOnly op := by
  intro op member s
  simp only [decisionProgram, Crypto.BlsFpSqrt.RISCV64.repetitions, Crypto.BlsFpSqrt.RISCV64.scanStep,
    Crypto.BlsFpSqrt.RISCV64.compareData, Crypto.BlsFpSqrt.RISCV64.compareCursors,
    Crypto.BlsFpSqrt.RISCV64.compareHead, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
  repeat' (first | subst op | rcases member with member | member)
  all_goals simp_all [Crypto.BlsFpSqrt.RISCV64.continueScan, Crypto.BlsFpSqrt.RISCV64.reject,
    Crypto.Poly1305.RISCV64.scalar, Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses, isWrite]


theorem square_setup_read_only : ∀ op ∈ squareArguments ++ [call 1], readOnly op := by
  intro op member s
  simp only [squareArguments, call, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
  repeat' (first | subst op | rcases member with member | member)
  all_goals simp_all [Crypto.BlsFpSqrt.RISCV64.wrapped, Crypto.Poly1305.RISCV64.scalar, Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses, isWrite]

theorem failure_return_read_only : ∀ op ∈ Crypto.BlsFpSqrt.RISCV64.finish 10, readOnly op := by
  intro op member s
  simp [Crypto.BlsFpSqrt.RISCV64.finish, Crypto.BlsFpSqrt.RISCV64.setStatus,
    Crypto.HMACSHA256.RISCV64.returnCode, Crypto.HMACSHA256.RISCV64.frameSlots,
    Crypto.HMACSHA256.RISCV64.loadOne, Crypto.BlsFpSqrt.RISCV64.wrapped,
    List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at member
  repeat' (first | subst op | rcases member with member | member)
  all_goals simp_all [Crypto.BlsFpSqrt.RISCV64.wrapped, Crypto.Poly1305.RISCV64.scalar, Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses, isWrite]

end Crypto.BlsFpSqrt.RISCV64.Standard
