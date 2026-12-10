import Proofs.BlsFpSqrt.X86StandardChildWrites
namespace Crypto.BlsFpSqrt.X86_64.Standard
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event ReportedAccess ObservedByte)
open Crypto.Poly1305.X86_64 (localAccesses)
open Crypto.X25519.Mul.X86_64 (publicEvents)
open Crypto.BlsFpSqrt.X86_64 (compareWord compareSetup compareTest xorRight accumulateWord repetitions reject finish setStatus)

def readOnly (op : Instr) : Prop := ∀ s : Cpu, ∀ a ∈ (localAccesses s op).getD [], a.write = false

theorem events_read_only (ops : List Instr) (s : Cpu) (safe : ∀ op ∈ ops, readOnly op) :
    ∀ e ∈ publicEvents ops s, ∀ p, ¬(ReportedAccess e.1 e.2.1 e.2.2).writes p := by
  induction ops generalizing s with
  | nil => simp [publicEvents]
  | cons op rest ih =>
    intro e member p writes
    change e ∈ (s.rip, op, (localAccesses s op).getD []) :: publicEvents rest (step op s) at member
    rcases List.mem_cons.mp member with rfl | later
    · obtain ⟨a, hit, isWrite, _⟩ := writes
      have := safe op List.mem_cons_self s a hit
      simp_all
    · exact ih _ (fun i h => safe i (List.mem_cons_of_mem _ h)) e later p writes

theorem square_read_only : ∀ op ∈ squareArguments, readOnly op := by
  intro op member s a hit
  simp [squareArguments] at member
  rcases member with rfl | rfl | rfl <;>
    simp [Crypto.Poly1305.X86_64.leaWord, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses] at hit

theorem decision_read_only : ∀ op ∈ decisionProgram, readOnly op := by
  intro op member s a hit
  simp [decisionProgram, repetitions, compareSetup, compareWord] at member
  repeat' (first | subst op | rcases member with member | member)
  all_goals simp_all [Crypto.Poly1305.X86_64.leaWord, Crypto.Poly1305.X86_64.loadWord,
    compareTest, xorRight, accumulateWord, reject, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]

theorem failure_read_only : ∀ op ∈ finish 10, readOnly op := by
  intro op member s a hit
  simp [finish, setStatus, Crypto.HMACSHA256.X86_64.returnCode, Crypto.HMACSHA256.X86_64.returnSlots, Crypto.HMACSHA256.X86_64.popInstruction] at member
  repeat' (first | subst op | rcases member with member | member)
  all_goals simp_all [localAccesses, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]
