import Proofs.BlsFp2SignBit.RISCVStandardResult
import Proofs.BlsFp2SignBit.RISCVStandardScanReplay
import Proofs.BlsFp2SignBit.RISCVStandardReturn

namespace Crypto.BlsFp2SignBit.RISCV64.StandardCall

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access Width)
open Crypto.Poly1305.RISCV64 (DataGrants execute dataGrants_append fragment_replay Op Replay)
open Crypto.X25519.Add.RISCV64 (scalar execute_append)
open Crypto.P256.ModAdd.RISCV64 (SizedWindows)
open Crypto.BlsFpCanonical.RISCV64 (saved phase_grants permitted_after)
open Crypto.Kzg.FrCanonical.RISCV64 (read_window write_window)

variable {base : Addr} {c : Invocation base}

theorem prepare_grants (s : CPU) : DataGrants prepareFold s := ⟨rfl, rfl, rfl, trivial⟩

theorem loop_reads {s : CPU} {events : List (List Access)} (run : LinkedRun base c.cpu events s) (ready : BeforeSelect c s)
    (i : Nat) (fits : i < 6) :
    (Access.read ((execute prepareFold s).reg 29#5 + BitVec.ofNat 64 (8 * i)) .double).permitted
      (execute prepareFold s).mem = true := by
  have effect := prepare_effect s
  rw [effect.cursor, ready.input, BitVec.add_assoc, ← BitVec.ofNat_add, effect.memory]
  have grant := read_window c.cpu _ c.inputValid c.inputAlign c.readInput (48 + 8 * i)
    (by omega) (by change 48 + 8 * i + 8 ≤ 96; omega)
  simp only [Access.permitted, Width.bytes, Bool.and_eq_true] at grant ⊢
  exact ⟨grant.1, run.keeps_read _ _ grant.2⟩

def selectHead := selectSign.dropLast
def writeSign : Op := scalar (.store .double 7 9 0) 4

private theorem keep_pointer (s : CPU) : (execute selectHead s).reg 9#5 = s.reg 9#5 := by
  simp (config := {decide := true}) [selectHead, selectSign, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3500000 in
theorem select_grants {s : CPU} {events : List (List Access)} (path : LinkedRun base c.cpu events s) (ready : BeforeSelect c s) :
    DataGrants selectSign (reduced s) := by
  let state := reduced s
  have effect := reduce_effect s
  have stack : state.reg 2#5 = (outerFrame c.cpu).base := effect.stack.trans (ready.stack.trans (outer_location _).symm)
  have readStack : SizedWindows 128 [2#5] [] state := by
    refine ⟨?_, by simp⟩
    intro reg member offset aligned fits
    obtain rfl := List.mem_singleton.mp member
    rw [stack, effect.memory]
    have access := read_window c.cpu _ (outer_valid c) (outer_aligned c)
      (fun p inside => c.readStack p (outer_inside c p inside)) offset aligned fits
    simp only [Access.permitted, Width.bytes, Bool.and_eq_true] at access ⊢
    exact ⟨access.1, path.keeps_read _ _ access.2⟩
  have head := phase_grants (ops := selectHead) readStack (by decide +kernel)
  have dest := (keep_pointer state).trans (effect.output.trans ready.output)
  have allowed := write_window c.cpu _ c.outputValid c.outputAlign c.writeOutput 0 (by decide) (by decide : 0 + 8 ≤ 8)
  have readyWrite : (Access.write ((execute selectHead state).reg 9#5 + 0#64) .double).permitted
      (execute selectHead state).mem = true := by
    rw [dest]
    apply permitted_after
    rw [effect.memory]
    simp only [Access.permitted, Width.bytes, Bool.and_eq_true] at allowed ⊢
    exact ⟨allowed.1, path.keeps_write _ _ allowed.2⟩
  change DataGrants (selectHead ++ [writeSign]) state
  rw [dataGrants_append]
  exact ⟨head, by
    change ((Access.write ((execute selectHead state).reg 9#5 + 0#64) .double).permitted
      (execute selectHead state).mem && true) = true ∧ True
    simp only [readyWrite, Bool.and_true, true_and]⟩

theorem restore_grants {s : CPU} {events : List (List Access)}
    (path : LinkedRun base c.cpu events s) (stack : s.reg 2#5 = frameBase c.cpu) :
    DataGrants restore s := by
  let t := Crypto.BlsFpSignBit.RISCV64.StandardCall.mark s
  have frame : SizedWindows 128 [2#5] [] t := by
    refine ⟨?_, by simp⟩
    intro reg member offset aligned fits
    obtain rfl := List.mem_singleton.mp member
    change (Access.read (t.reg 2#5 + BitVec.ofNat 64 offset) .double).permitted t.mem = true
    rw [show t.reg 2#5 = s.reg 2#5 from Crypto.BlsFpSignBit.RISCV64.StandardCall.mark_stack s,
      show t.mem = s.mem from Crypto.BlsFpSignBit.RISCV64.StandardCall.mark_memory s, stack, ← outer_location]
    have read := read_window c.cpu _ (outer_valid c) (outer_aligned c)
      (fun p inside => c.readStack p (outer_inside c p inside)) offset aligned fits
    simp only [Access.permitted, Width.bytes, Bool.and_eq_true] at read ⊢
    exact ⟨read.1, path.keeps_read _ _ read.2⟩
  change (true = true) ∧ DataGrants (restoreLoads saved.zipIdx ++ [scalar (.addi 2 2 128) 2, scalar .ret 2]) t
  refine ⟨rfl, ?_⟩
  rw [dataGrants_append]
  exact ⟨phase_grants frame (by decide +kernel), ⟨rfl, rfl, trivial⟩⟩

end Crypto.BlsFp2SignBit.RISCV64.StandardCall
