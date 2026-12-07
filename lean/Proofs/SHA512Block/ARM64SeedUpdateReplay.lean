import Proofs.SHA512Block.ARM64SeedCopyLoop
import Proofs.SHA512Block.ARM64FinalCodeReplay

namespace Crypto.SHA512Block.ARM64

open Crypto.ARM64.Imported (runDecoded InstructionObservation)
open Crypto.Poly1305.ARM64 (Replay routineImage checkStraightLine checkStraightLine_permitted fragment_replay localInstruction)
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
theorem seedCopyPrefix_replays_at {bytes : List (Array UInt8)} {off : Nat}
    (testCode : checkStraightLine (routineImage bytes) off seedCopyTest = true)
    (copyCode : checkStraightLine (routineImage bytes) (off + 4) seedCopyByte = true)
    (base : Word) (s : Arm64.State) (pc : s.pc = base + BitVec.ofNat 64 off)
    (loaded : (routineImage bytes base).CodeLoaded s.mem) (running : s.status = .Running)
    (access : SeedCopyGrants s) (n : Nat) (fit : n ≤ 32) : FinalReplay bytes base s (seedCopyPrefix s n) := by
  induction n with
  | zero => exact ⟨[], [], .nil s running, rfl⟩
  | succ n ih =>
    let mid := seedCopyPrefix s n
    let checked := runDecoded seedCopyTest mid
    have before := seedCopyPrefix_effect s access n (by omega)
    have after := seedCopyPrefix_effect s access (n + 1) fit
    have test := seedCopyTest_effect mid
    have left := ih (by omega)
    have control : FinalReplay bytes base mid checked :=
      FinalReplay.fragment testCode (before.pc.trans pc) (left.keepCode loaded)
        (test.status.trans (before.status.trans running))
    have nonzero : mid.readReg64 .x10 ≠ 0#64 := by
      have positive : ∀ i : Fin 32, 32#64 - BitVec.ofNat 64 i.val ≠ 0#64 := by decide +kernel
      rw [before.left]
      exact positive ⟨n, by omega⟩
    have copyPC : checked.pc = base + BitVec.ofNat 64 (off + 4) := by
      rw [test.pc, if_neg nonzero, before.pc, pc, BitVec.add_assoc, BitVec.ofNat_add]
    have step := FinalReplay.fragment copyCode copyPC (control.keepCode (left.keepCode loaded))
      (after.status.trans running)
    exact left.trans (control.trans step)

theorem copySeedBuffer_replays_at {bytes : List (Array UInt8)} {off : Nat}
    (testCode : checkStraightLine (routineImage bytes) off seedCopyTest = true)
    (copyCode : checkStraightLine (routineImage bytes) (off + 4) seedCopyByte = true)
    (base : Word) (s : Arm64.State) (pc : s.pc = base + BitVec.ofNat 64 off)
    (loaded : (routineImage bytes base).CodeLoaded s.mem) (running : s.status = .Running)
    (access : SeedCopyGrants s) : FinalReplay bytes base s (copySeedBuffer s) := by
  have copied := seedCopyPrefix_replays_at testCode copyCode base s pc loaded running access 32 (by decide)
  have state := seedCopyPrefix_effect s access 32 (by decide)
  have test := seedCopyTest_effect (seedCopyPrefix s 32)
  exact copied.trans (FinalReplay.fragment testCode (state.pc.trans pc) (copied.keepCode loaded)
    (test.status.trans (state.status.trans running)))

theorem seedCopyPrefix_replays (base : Word) (s : Arm64.State) (pc : s.pc = base + 172#64)
    (loaded : (SeedRoutine.update.image base).CodeLoaded s.mem) (running : s.status = .Running)
    (access : SeedCopyGrants s) (n : Nat) (fit : n ≤ 32) : UpdatePath base s (seedCopyPrefix s n) :=
  seedCopyPrefix_replays_at seedCopy_decodes.1 seedCopy_decodes.2 base s pc loaded running access n fit

theorem copySeedBuffer_replays (base : Word) (s : Arm64.State) (pc : s.pc = base + 172#64)
    (loaded : (SeedRoutine.update.image base).CodeLoaded s.mem) (running : s.status = .Running)
    (access : SeedCopyGrants s) : UpdatePath base s (copySeedBuffer s) :=
  copySeedBuffer_replays_at seedCopy_decodes.1 seedCopy_decodes.2 base s pc loaded running access

end Crypto.SHA512Block.ARM64
