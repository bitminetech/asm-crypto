import Proofs.X25519.ARM64PublicRound

namespace Crypto.X25519.Ladder.ARM64

open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (Replay linear_pc)
open Crypto.AES128CTR.ARM64 (PublicRegisters checkPublicTransfer public_transfer)

private def arithmeticNoSP : Arm64.Instr → Bool
  | .addSubCarry _ _ target .. | .dataProc3 _ _ target .. | .condSelect _ _ target .. =>
    decide (target ≠ .sp)
  | _ => false

private def reductionPublic (op : Arm64.Instr) : Bool :=
  checkPublicTransfer [] [] op false && !Crypto.AES128CTR.ARM64.needsFlags [op] || arithmeticNoSP op

private theorem no_sp_write (s : Arm64.State) (width : Arm64.RegWidth) (reg : Arm64.Reg) (data : BitVec 64)
    (safe : reg ≠ .sp) : (s.writeReg width reg data).sp = s.sp := by
  cases width <;> cases reg <;> simp_all [Arm64.State.writeReg, Arm64.State.writeReg64,
    Arm64.RegFile.write] <;> split <;> rfl

private theorem arithmetic_state (op : Arm64.Instr) (s : Arm64.State) (safe : arithmeticNoSP op = true) :
    (execute op s).sp = s.sp ∧ dataAccesses op s = [] ∧ Crypto.Poly1305.ARM64.sequential op = true := by
  cases op <;> simp only [arithmeticNoSP, decide_eq_true_eq, Bool.false_eq_true] at safe
  all_goals refine ⟨?_, rfl, rfl⟩
  all_goals simp only [execute, Arm64.execInstWithSvc, Arm64.execAddSubCarry, Arm64.execDataProc3,
    Arm64.execCondSelect]
  all_goals repeat' split
  all_goals first
    | rfl
    | change (Arm64.State.writeReg _ _ _ _).sp = _
      exact no_sp_write _ _ _ _ safe
    | change (Arm64.State.writeReg64 _ _ _).sp = _
      exact no_sp_write _ .W64 _ _ safe

private theorem arithmetic_public (op : Arm64.Instr) (s t : Arm64.State)
    (forms : reductionPublic op = true) (same : PublicRegisters [] s t)
    (liveS : (execute op s).status = .Running) (liveT : (execute op t).status = .Running) :
    instructionObservation op s = instructionObservation op t ∧
      PublicRegisters [] (execute op s) (execute op t) := by
  simp only [reductionPublic, Bool.or_eq_true, Bool.and_eq_true] at forms
  rcases forms with ⟨ordinary, ordinaryFlags⟩ | extra
  · have noFlags : Crypto.AES128CTR.ARM64.needsFlags [op] = true → s.pstate = t.pstate := by
      intro need
      rw [need] at ordinaryFlags
      contradiction
    exact (public_transfer (tail := []) same noFlags ordinary liveS liveT).1 |> fun event =>
      ⟨event, (public_transfer (tail := []) same noFlags ordinary liveS liveT).2.1⟩
  · obtain ⟨stackS, dataS, seq⟩ := arithmetic_state op s extra
    obtain ⟨stackT, dataT, _⟩ := arithmetic_state op t extra
    have nextPC : (execute op s).pc = (execute op t).pc :=
      (linear_pc op seq s liveS).trans ((congrArg (· + 4#64) same.pc).trans (linear_pc op seq t liveT).symm)
    have nextSP := stackS.trans (same.stack.trans stackT.symm)
    have event : instructionObservation op s = instructionObservation op t := by
      change (⟨s.pc, (execute op s).pc, s.sp, (execute op s).sp, dataAccesses op s⟩ : InstructionObservation) =
        ⟨t.pc, (execute op t).pc, t.sp, (execute op t).sp, dataAccesses op t⟩
      rw [dataS, dataT, same.pc, same.stack, nextPC, nextSP]
    exact ⟨event, ⟨nextPC, nextSP, by simp⟩⟩

private theorem arithmetic_trace {program : Arm64.Program} {s t outS outT : Arm64.State}
    {code : List Arm64.Instr} {eventsS eventsT : List InstructionObservation}
    (x : Replay program s code eventsS outS) (y : Replay program t code eventsT outT)
    (same : PublicRegisters [] s t) (forms : code.all reductionPublic = true) :
    eventsS = eventsT ∧ PublicRegisters [] outS outT := by
  induction x generalizing t outT eventsT with
  | nil => cases y; exact ⟨rfl, same⟩
  | step _ _ _ rest ih =>
    cases y with
    | step _ _ _ next =>
      simp only [List.all_cons, Bool.and_eq_true] at forms
      obtain ⟨step, paired⟩ := arithmetic_public _ _ _ forms.1 same rest.running next.running
      obtain ⟨later, final⟩ := ih next paired forms.2
      exact ⟨congrArg₂ List.cons step later, final⟩

theorem paired_reduction {base : BitVec 64} {s t outS outT : Arm64.State} {left right : List InstructionObservation}
    (x : Replay (image base) s reduction left outS) (y : Replay (image base) t reduction right outT)
    (same : PublicRegisters [] s t) : PairedReplay base s t outS outT := by
  obtain ⟨events, _⟩ := arithmetic_trace x y same (by decide +kernel)
  have allowed := Crypto.Poly1305.ARM64.checkStraightLine_permitted reduce_replay_bytes
  exact ⟨_, LinkedReplay.ofLocal x .ladder allowed, events ▸ LinkedReplay.ofLocal y .ladder allowed⟩

end Crypto.X25519.Ladder.ARM64
