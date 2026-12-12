import Proofs.KzgFrPow.RISCVPublicBody
import Proofs.KzgFrPow.RISCVSchedule

namespace Crypto.Kzg.FrPow.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg)
open Crypto.X25519.Invert.RISCV64 (scalar observations)
open Crypto.X25519.Invert.RISCV64 (Op)

attribute [local irreducible] afterBody callerOutput statusWritten readyScan

private theorem output_public {base : Addr} {a b : Invocation base} (same : PublicCall a b) :
    callerOutputEvents a.cpu = callerOutputEvents b.cpu := by
  have l := a.body
  have r := b.body
  have init := initial_public same
  have pc := l.pc.trans r.pc.symm
  have stack := l.stack.trans (init.stack.trans r.stack.symm)
  have dest := l.destination.trans (init.destination.trans r.destination.symm)
  have observational : observations outputSetup (afterBody a.cpu) = observations outputSetup (afterBody b.cpu) := by
    rw [out_cursors_trace, out_cursors_trace, pc]
  obtain ⟨pcA, srcA, dstA, countA, _, _⟩ := output_cursors_effect (afterBody a.cpu)
  obtain ⟨pcB, srcB, dstB, countB, _, _⟩ := output_cursors_effect (afterBody b.cpu)
  have publicCursors : PublicCopy (outputCursors (afterBody a.cpu)) (outputCursors (afterBody b.cpu)) :=
    ⟨pcA.trans ((congrArg (· + 6#64) pc).trans pcB.symm), srcA.trans (stack.trans srcB.symm),
      dstA.trans (dest.trans dstB.symm), countA.trans countB.symm⟩
  exact congrArg₂ List.append observational (copy_events_public 4 publicCursors)

private theorem frame_exit_public (n : Nat) (slots : List (Reg × Nat))
    (other : ∀ r ∈ slots, r.1 ≠ 2#5) {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    observations (restoreLoads n slots ++ [scalar (.addi 2 2 (BitVec.ofNat 64 (allocation n))) 2, scalar .ret 2]) s =
      observations (restoreLoads n slots ++ [scalar (.addi 2 2 (BitVec.ofNat 64 (allocation n))) 2, scalar .ret 2]) t := by
  induction slots generalizing s t with
  | nil =>
    change [[Access.fetch s.pc 2], [Access.fetch (s.pc + 2#64) 2]] = _
    rw [pc]
    rfl
  | cons slot tail ih =>
    rcases slot with ⟨r, i⟩
    let op := scalar (.load .double r 2 (BitVec.ofNat 64 (n + 8 * i))) 2
    change observations (op :: _) s = observations (op :: _) t
    simp only [observations]
    congr 1
    · change [Access.fetch s.pc 2, Access.read (s.reg 2#5 + _) .double] = _
      rw [pc, sp]
      rfl
    · apply ih (fun item hit => other item (List.mem_cons_of_mem _ hit))
      · change s.pc + 2#64 = t.pc + 2#64
        rw [pc]
      · have notsp := other (r,i) List.mem_cons_self
        change (s.put r _).reg 2#5 = (t.put r _).reg 2#5
        simp only [Crypto.RISCV64.reg_put, if_neg (Ne.symm notsp), sp]

private theorem power_exit_public {base : Addr} {a b : Invocation base} (same : PublicCall a b) :
    finishEvents a.cpu = finishEvents b.cpu := by
  have statusTrace : observations [statusZero] (callerOutput a.cpu) = observations [statusZero] (callerOutput b.cpu) := by
    change [[Access.fetch (callerOutput a.cpu).pc 2]] = [[Access.fetch (callerOutput b.cpu).pc 2]]
    rw [a.output_pointer.1, b.output_pointer.1]
  have bodyStack := a.body.stack.trans ((initial_public same).stack.trans b.body.stack.symm)
  have sp := a.status_sp.trans (a.output_pointer.2.trans (bodyStack.trans (b.output_pointer.2.symm.trans b.status_sp.symm)))
  have pc := a.after_status.trans b.after_status.symm
  have loads := frame_exit_public 96 saved.zipIdx (by decide +kernel) pc sp
  refine congrArg₂ List.append statusTrace ?_
  exact loads

theorem serial_events_public {base : Addr} {a b : Invocation base} (same : PublicCall a b) :
    serialEvents a.cpu = serialEvents b.cpu := by
  unfold serialEvents beforePowerReturnEvents
  rw [setup_prefix_public same, body_events_public same, output_public same, power_exit_public same]

end Crypto.Kzg.FrPow.RISCV64
