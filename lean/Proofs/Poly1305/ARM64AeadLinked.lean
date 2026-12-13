import Proofs.Poly1305.ARM64LinkedPermissions
import Proofs.Poly1305.ARM64LinkedABI
import Proofs.Poly1305.ARM64LinkedScheduling
import Proofs.ChaCha20.ARM64XorEqual

namespace Crypto.Poly1305.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.ChaCha20.ARM64 (execute callBlock)

private theorem chacha_operation (op : Arm64.Instr)
    (admitted : Crypto.ChaCha20.ARM64.localInstruction op = true) : LinkedOperation op := by
  simp only [Crypto.ChaCha20.ARM64.localInstruction, Bool.or_eq_true, decide_eq_true_eq] at admitted
  rcases admitted with ordinary | rfl
  · exact .localStep (by simp [localInstruction, ordinary])
  · exact .call _

private theorem chacha_mem {entry exit : Arm64.State} {base : Word} {ops : List Arm64.Instr}
    {events : List InstructionObservation} (body : Crypto.ChaCha20.ARM64.Replay base entry ops events exit)
    (localOps : ops.all Crypto.ChaCha20.ARM64.localInstruction = true) :
    (∀ p, exit.mem.perm p = entry.mem.perm p) ∧
    (∀ p n, entry.mem.canRead p n = true → exit.mem.canRead p n = true) ∧
    (∀ image : Arm64.Program, image.CodeLoaded entry.mem → image.CodeLoaded exit.mem) := by
  induction body with
  | nil => exact ⟨fun _ => rfl, fun _ _ h => h, fun _ h => h⟩
  | @step s out i tail seen _ _ _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at localOps
    obtain ⟨perm, read, code⟩ := ih localOps.2
    cases chacha_operation i localOps.1 with
    | localStep allowed =>
      exact ⟨fun p => (perm p).trans (local_permissions _ allowed _ _),
        fun p n before => read p n (local_keeps_read _ allowed _ _ _ before),
        fun img loaded => code img (local_codeLoaded _ allowed _ loaded)⟩
    | call d =>
      change (∀ p, out.mem.perm p = s.mem.perm p) ∧
        (∀ p n, s.mem.canRead p n = true → out.mem.canRead p n = true) ∧ _
      rw [call_state] at perm read code
      exact ⟨perm, read, code⟩

inductive AeadReplay (base : Word) : Arm64.State → List InstructionObservation → Arm64.State → Prop where
  | poly {s t : Arm64.State} {events : List InstructionObservation}
      (proof : LinkedExecution base s events t) : AeadReplay base s events t
  | cipher {s t : Arm64.State} {ops : List Arm64.Instr} {events : List InstructionObservation}
      (proof : Crypto.ChaCha20.ARM64.Replay (LinkedRoutine.chaCha20.address base) s ops events t)
      (localOps : ops.all Crypto.ChaCha20.ARM64.localInstruction = true)
      (abi : ModeledCPUABI s t) : AeadReplay base s events t
  | append {s t u : Arm64.State} {first second : List InstructionObservation}
      (front : AeadReplay base s first t) (back : AeadReplay base t second u) : AeadReplay base s (first ++ second) u

theorem AeadReplay.permissions {base : Word} {s t : Arm64.State} {obs : List InstructionObservation}
    (run : AeadReplay base s obs t) (p : Word) : t.mem.perm p = s.mem.perm p := by
  induction run with
  | poly trace => exact trace.keeps_permissions p
  | cipher proof known _ => exact (chacha_mem proof known).1 p
  | append _ _ first second => exact second.trans first

theorem AeadReplay.keeps_read {base : Word} {s t : Arm64.State} {obs : List InstructionObservation}
    (run : AeadReplay base s obs t) (p : Word) (n : Nat) (read : s.mem.canRead p n = true) :
    t.mem.canRead p n = true := by
  induction run with
  | poly trace => exact trace.keeps_read p n read
  | cipher proof known _ => exact (chacha_mem proof known).2.1 p n read
  | append _ _ first second => exact second (first read)

theorem AeadReplay.keeps_write {base : Word} {s t : Arm64.State} {obs : List InstructionObservation}
    (run : AeadReplay base s obs t) (p : Word) (n : Nat) : t.mem.canWrite p n = s.mem.canWrite p n := by
  unfold Arm64.Memory.canWrite
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp only [Arm64.Memory.allPerm, run.permissions, ih]

theorem AeadReplay.keeps_code {base : Word} {s t : Arm64.State} {obs : List InstructionObservation}
    (run : AeadReplay base s obs t) (image : Arm64.Program) (code : image.CodeLoaded s.mem) : image.CodeLoaded t.mem := by
  induction run with
  | poly trace => exact trace.keeps_code image code
  | cipher proof known _ => exact (chacha_mem proof known).2.2 image code
  | append _ _ first second => exact second (first code)

theorem AeadReplay.borrowed_accesses {base : Word} {s t : Arm64.State} {obs : List InstructionObservation}
    (run : AeadReplay base s obs t) {scope : BorrowScope} (g : ScopedPermissions scope s.mem) :
    ∀ e ∈ obs, CallAccess scope (observedAccessEvent e) := by
  induction run with
  | poly trace => exact trace.borrowed_accesses g
  | cipher proof known _ => exact proof.borrowed_accesses known g
  | append front back first second =>
    intro e hit
    rcases List.mem_append.mp hit with a | b
    · exact first g e a
    · exact second (g.transport front.permissions) e b

theorem AeadReplay.abi_fields {base : Word} {s t : Arm64.State} {events : List InstructionObservation}
    (run : AeadReplay base s events t) : NativeABIFields s t := by
  induction run with
  | poly execution => exact execution.abi_fields
  | cipher _ _ abi =>
    exact ⟨congrFun abi.nonvolatile ⟨0, by decide⟩, abi.vectors, abi.fpsr, abi.threadPointer⟩
  | append _ _ first second =>
    exact ⟨second.platform.trans first.platform, second.vectors.trans first.vectors,
      second.fpsr.trans first.fpsr, second.tls.trans first.tls⟩

inductive AeadSchedule (base : Word) {scope : BorrowScope} (env : BorrowEnvironment scope (fun _ => True)) :
    Nat → Arm64.State → List InstructionObservation → Arm64.State → Prop where
  | poly {tick : Nat} {s t : Arm64.State} {events : List InstructionObservation}
      (proof : LinkedSchedule base env tick s events t) : AeadSchedule base env tick s events t
  | cipher {tick : Nat} {s t : Arm64.State} {events : List InstructionObservation}
      (proof : Crypto.ChaCha20.ARM64.ScheduledExecution (LinkedRoutine.chaCha20.address base) env tick s events t) :
      AeadSchedule base env tick s events t
  | append {tick : Nat} {s t u : Arm64.State} {first second : List InstructionObservation}
      (front : AeadSchedule base env tick s first t) (back : AeadSchedule base env (tick + first.length) t second u) :
      AeadSchedule base env tick s (first ++ second) u

theorem AeadReplay.scheduled {base : Word} {s t : Arm64.State} {obs : List InstructionObservation}
    (run : AeadReplay base s obs t) {scope : BorrowScope} (env : BorrowEnvironment scope (fun _ => True))
    (g : ScopedPermissions scope s.mem) (tick : Nat) (actual : Arm64.State)
    (cpu : CPUProjection s = CPUProjection actual) (cells : SameCellsOn scope.protected s.mem actual.mem) :
    ∃ out, AeadSchedule base env tick actual obs out ∧ CPUProjection t = CPUProjection out ∧
      SameCellsOn scope.protected t.mem out.mem := by
  induction run generalizing actual tick with
  | poly trace =>
    obtain ⟨out, actual, regs, bytes⟩ := trace.scheduled env g tick actual cpu cells
    exact ⟨out, .poly actual, regs, bytes⟩
  | cipher proof known _ =>
    obtain ⟨out, actual, regs, bytes⟩ := proof.scheduled known env g tick actual cpu cells
    exact ⟨out, .cipher actual, regs, bytes⟩
  | @append s t u first second front back runFront runBack =>
    obtain ⟨mid, x, regs, bytes⟩ := runFront g tick actual cpu cells
    obtain ⟨out, y, final, wrote⟩ := runBack (g.transport front.permissions) (tick + first.length) mid regs bytes
    exact ⟨out, .append x y, final, wrote⟩

theorem AeadReplay.scheduled_with_accesses {base : Word} {s t : Arm64.State} {obs : List InstructionObservation}
    (run : AeadReplay base s obs t) {scope : BorrowScope} (env : BorrowEnvironment scope (fun _ => True))
    (owned : ∀ e ∈ obs, CallAccess scope (observedAccessEvent e)) (tick : Nat) (actual : Arm64.State)
    (cpu : CPUProjection s = CPUProjection actual) (cells : SameCellsOn scope.protected s.mem actual.mem) :
    ∃ out, AeadSchedule base env tick actual obs out ∧ CPUProjection t = CPUProjection out ∧
      SameCellsOn scope.protected t.mem out.mem := by
  induction run generalizing actual tick with
  | poly trace =>
    obtain ⟨out, actual, regs, bytes⟩ := trace.scheduled_with_accesses env owned tick actual cpu cells
    exact ⟨out, .poly actual, regs, bytes⟩
  | cipher proof known _ =>
    obtain ⟨out, actual, regs, bytes⟩ := proof.scheduled_with_accesses known env owned tick actual cpu cells
    exact ⟨out, .cipher actual, regs, bytes⟩
  | @append s t u first second front back runFront runBack =>
    obtain ⟨mid, x, regs, bytes⟩ := runFront (fun e h => owned e (List.mem_append_left _ h)) tick actual cpu cells
    obtain ⟨out, y, final, wrote⟩ := runBack (fun e h => owned e (List.mem_append_right _ h)) (tick + first.length) mid regs bytes
    exact ⟨out, .append x y, final, wrote⟩

end Crypto.Poly1305.ARM64
