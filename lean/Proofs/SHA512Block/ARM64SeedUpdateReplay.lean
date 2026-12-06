import Proofs.SHA512Block.ARM64SeedCopyLoop

namespace Crypto.SHA512Block.ARM64

open Crypto.ARM64.Imported (runDecoded InstructionObservation)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine checkStraightLine_permitted fragment_replay localInstruction)
open Crypto.Reference.SHA512Block (Word)

def UpdatePath (base : Word) (s out : Arm64.State) : Prop :=
  ∃ (code : List Arm64.Instr) (events : List InstructionObservation),
    Replay (SeedRoutine.update.image base) s code events out ∧ code.all localInstruction = true

theorem UpdatePath.fragment {base : Word} {s : Arm64.State} {off : Nat} {code : List Arm64.Instr}
    (checked : checkStraightLine SeedRoutine.update.image off code = true)
    (pc : s.pc = base + BitVec.ofNat 64 off) (loaded : (SeedRoutine.update.image base).CodeLoaded s.mem)
    (done : (runDecoded code s).status = .Running) : UpdatePath base s (runDecoded code s) := by
  obtain ⟨events, ran⟩ := fragment_replay checked pc loaded done
  exact ⟨code, events, ran, checkStraightLine_permitted checked⟩

theorem UpdatePath.keepCode {base : Word} {s out : Arm64.State} (path : UpdatePath base s out)
    (loaded : (SeedRoutine.update.image base).CodeLoaded s.mem) : (SeedRoutine.update.image base).CodeLoaded out.mem := by
  obtain ⟨_, _, ran, safe⟩ := path
  exact ran.keeps_code safe loaded

theorem UpdatePath.trans {base : Word} {s mid out : Arm64.State}
    (left : UpdatePath base s mid) (right : UpdatePath base mid out) : UpdatePath base s out := by
  obtain ⟨a, ae, ap, asafe⟩ := left
  obtain ⟨b, be, bp, bsafe⟩ := right
  exact ⟨a ++ b, ae ++ be, ap.append bp, by simp [asafe, bsafe]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem seedCopyPrefix_replays (base : Word) (s : Arm64.State) (pc : s.pc = base + 172#64)
    (loaded : (SeedRoutine.update.image base).CodeLoaded s.mem) (running : s.status = .Running)
    (access : SeedCopyGrants s) (n : Nat) (fit : n ≤ 32) : UpdatePath base s (seedCopyPrefix s n) := by
  induction n with
  | zero => exact ⟨[], [], .nil s running, rfl⟩
  | succ n ih =>
    let mid := seedCopyPrefix s n
    let checked := runDecoded seedCopyTest mid
    have before := seedCopyPrefix_effect s access n (by omega)
    have after := seedCopyPrefix_effect s access (n + 1) fit
    have test := seedCopyTest_effect mid
    have left := ih (by omega)
    have control : UpdatePath base mid checked :=
      UpdatePath.fragment seedCopy_decodes.1 (before.pc.trans pc) (left.keepCode loaded)
        (test.status.trans (before.status.trans running))
    have nonzero : mid.readReg64 .x10 ≠ 0#64 := by
      have positive : ∀ i : Fin 32, 32#64 - BitVec.ofNat 64 i.val ≠ 0#64 := by decide +kernel
      rw [before.left]
      exact positive ⟨n, by omega⟩
    have copyPC : checked.pc = base + 176#64 := by
      rw [test.pc, if_neg nonzero, before.pc, pc, BitVec.add_assoc]
      rfl
    have step := UpdatePath.fragment seedCopy_decodes.2 copyPC (control.keepCode (left.keepCode loaded))
      (after.status.trans running)
    exact left.trans (control.trans step)

theorem copySeedBuffer_replays (base : Word) (s : Arm64.State) (pc : s.pc = base + 172#64)
    (loaded : (SeedRoutine.update.image base).CodeLoaded s.mem) (running : s.status = .Running)
    (access : SeedCopyGrants s) : UpdatePath base s (copySeedBuffer s) := by
  have copied := seedCopyPrefix_replays base s pc loaded running access 32 (by decide)
  have state := seedCopyPrefix_effect s access 32 (by decide)
  have test := seedCopyTest_effect (seedCopyPrefix s 32)
  exact copied.trans (UpdatePath.fragment seedCopy_decodes.1 (state.pc.trans pc) (copied.keepCode loaded)
    (test.status.trans (state.status.trans running)))

end Crypto.SHA512Block.ARM64
