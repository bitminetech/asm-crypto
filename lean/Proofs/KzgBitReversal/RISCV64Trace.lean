import Proofs.KzgBitReversal.RISCV64PublicFlow
import Proofs.Poly1305.RISCV64BlocksTrace

namespace Crypto.KzgBitReversal.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.Poly1305.RISCV64 (Op execute PublicFlow observations observations_append)
open Crypto.X25519.Add.RISCV64 (execute_append)

def PublicTrace (code : List Op) (before after : List Reg) : Prop :=
  ∀ {s t : CPU}, PublicFlow before s t →
    observations code s = observations code t ∧ PublicFlow after (execute code s) (execute code t)

def checkTrace (code : List Op) (before after : List Reg) : Bool :=
  (trackedPath code before).any fun known => after.all known.contains

theorem trace_checked {code : List Op} {before after : List Reg}
    (checked : checkTrace code before after = true) : PublicTrace code before after := by
  intro s t same
  unfold checkTrace at checked
  cases result : trackedPath code before with
  | none => simp [result] at checked
  | some known =>
    have subset : after.all known.contains = true := by simpa only [result, Option.any_some] using checked
    obtain ⟨obs, flow⟩ := tracked_path result same
    refine ⟨obs, flow.pc, fun r item => ?_⟩
    exact flow.regs r (List.contains_iff_mem.mp (List.all_eq_true.mp subset r item))

theorem PublicTrace.append {a b : List Op} {start mid final : List Reg}
    (early : PublicTrace a start mid) (late : PublicTrace b mid final) :
    PublicTrace (a ++ b) start final := by
  intro s t same
  obtain ⟨agrees, remaining⟩ := early same
  obtain ⟨after, kept⟩ := late remaining
  rw [observations_append, observations_append, execute_append, execute_append]
  exact ⟨congrArg₂ List.append agrees after, kept⟩

theorem loop_trace {step finish : List Op} {known after : List Reg}
    (advance : PublicTrace step known known) (exit : PublicTrace finish known after) (n : Nat) :
    PublicTrace (loopCode step finish n) known after := by
  induction n with
  | zero => exact exit
  | succ n ih => exact advance.append ih

def entryPublic : List Reg := [0#5, 1#5, 10#5, 11#5, 12#5]
def logPublic : List Reg := [5#5, 6#5] ++ entryPublic
def indexPublic : List Reg := [13#5, 14#5] ++ entryPublic
def reversePublic : List Reg := [15#5, 16#5, 17#5] ++ indexPublic
def swapPublic : List Reg := [15#5, 16#5, 28#5] ++ indexPublic

private theorem guard_trace : PublicTrace [zeroSize] entryPublic entryPublic :=
  trace_checked (by decide +kernel)
private theorem setup_log_trace : PublicTrace setupLog entryPublic logPublic :=
  trace_checked (by decide +kernel)
private theorem log_trace (n : Nat) : PublicTrace (logCode n) logPublic logPublic :=
  loop_trace (trace_checked (by decide +kernel)) (trace_checked (by decide +kernel)) n
private theorem setup_index_trace : PublicTrace setupIndex logPublic indexPublic :=
  trace_checked (by decide +kernel)
private theorem setup_reverse_trace : PublicTrace setupReverse indexPublic reversePublic :=
  trace_checked (by decide +kernel)
private theorem reverse_trace (n : Nat) : PublicTrace (reverseCode n) reversePublic reversePublic :=
  loop_trace (trace_checked (by decide +kernel)) (trace_checked (by decide +kernel)) n
private theorem compare_trace : PublicTrace [paired] reversePublic reversePublic :=
  trace_checked (by decide +kernel)
private theorem skip_trace : PublicTrace [paired] reversePublic indexPublic :=
  trace_checked (by decide +kernel)
private theorem addresses_trace : PublicTrace addresses reversePublic swapPublic :=
  trace_checked (by decide +kernel)
private theorem advance_trace : PublicTrace advance indexPublic indexPublic :=
  trace_checked (by decide +kernel)

private theorem exchange_trace (n : Nat) : PublicTrace (exchangeCode n) swapPublic swapPublic := by
  induction n with
  | zero => intro s t same; exact ⟨rfl, same⟩
  | succ n ih => exact PublicTrace.append (trace_checked (by decide +kernel) : PublicTrace exchange swapPublic swapPublic) ih

private theorem narrow {wide narrow : List Reg} {s t : CPU}
    (same : PublicFlow wide s t) (kept : narrow.all wide.contains = true) : PublicFlow narrow s t :=
  ⟨same.pc, fun r member => same.regs r (List.contains_iff_mem.mp (List.all_eq_true.mp kept r member))⟩

private theorem visit_trace {bits : Nat} (stride : Nat) (i : Index bits) :
    PublicTrace (visitCode stride i) indexPublic indexPublic := by
  unfold visitCode
  split
  · have whole : PublicTrace
        (setupReverse ++ reverseCode bits ++ [paired] ++ (addresses ++ exchangeCode (stride / 8)))
        indexPublic swapPublic :=
      PublicTrace.append (PublicTrace.append (PublicTrace.append setup_reverse_trace (reverse_trace bits))
        compare_trace) (PublicTrace.append addresses_trace (exchange_trace (stride / 8)))
    intro s t same
    obtain ⟨events, kept⟩ := whole same
    exact ⟨events, narrow kept (by decide +kernel)⟩
  · rw [List.append_nil]
    exact PublicTrace.append (PublicTrace.append setup_reverse_trace (reverse_trace bits)) skip_trace

private theorem scan_trace (bits stride n i : Nat) :
    PublicTrace (scanCode bits stride n i) indexPublic indexPublic := by
  induction n generalizing i with
  | zero => intro s t same; exact ⟨rfl, same⟩
  | succ n ih =>
    rw [scanCode]
    split
    · rename_i inside
      exact PublicTrace.append
        (PublicTrace.append (visit_trace stride ⟨i, inside⟩) advance_trace) (ih (i + 1))
    · intro s t same; exact ⟨rfl, same⟩

theorem invocation_trace (bits stride : Nat) {s t : CPU} (same : PublicFlow entryPublic s t) :
    observations (invocationCode bits stride) s = observations (invocationCode bits stride) t := by
  unfold invocationCode
  split
  · rw [List.append_nil]
    have completed : PublicTrace finish entryPublic entryPublic := trace_checked (by decide +kernel)
    exact ((guard_trace.append completed) same).1
  · have completed : PublicTrace finish indexPublic indexPublic := trace_checked (by decide +kernel)
    have prep : PublicTrace (setupLog ++ logCode bits ++ setupIndex) entryPublic indexPublic := PublicTrace.append (PublicTrace.append setup_log_trace (log_trace bits)) setup_index_trace
    have live : PublicTrace (setupLog ++ logCode bits ++ setupIndex ++ scanCode bits stride (2 ^ bits) 0)
        entryPublic indexPublic := PublicTrace.append prep (scan_trace bits stride (2 ^ bits) 0)
    exact ((PublicTrace.append (PublicTrace.append guard_trace live) completed) same).1

end Crypto.KzgBitReversal.RISCV64
