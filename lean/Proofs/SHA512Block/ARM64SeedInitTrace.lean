import Proofs.SHA512Block.ARM64SeedWrapperPath
import Proofs.AES128CTR.ARM64PublicFragment

namespace Crypto.SHA512Block.ARM64

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.Poly1305.ARM64 (Replay localInstruction)
open Crypto.AES128CTR.ARM64 (PublicRegisters replay_public_after_transfer)
open Crypto.Reference.SHA512Block (Word)

theorem seedInit_localForms : Crypto.SHA512.ARM64Ops.all localInstruction = true := by decide +kernel

theorem seedInit_tracePublic {base : Word} {s t : Arm64.State}
    (a : Crypto.SHA512.ARM64.Operands s) (b : Crypto.SHA512.ARM64.Operands t)
    (pcS : s.pc = base) (pcT : t.pc = base)
    (textS : (seedInitProgram base).CodeLoaded s.mem) (textT : (seedInitProgram base).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (same : PublicRegisters [0#5, 30#5] s t) :
    ∃ es : List InstructionObservation,
      Replay (seedInitProgram base) s Crypto.SHA512.ARM64Ops es (Crypto.SHA512.ARM64.armRun s) ∧
      Replay (seedInitProgram base) t Crypto.SHA512.ARM64Ops es (Crypto.SHA512.ARM64.armRun t) := by
  obtain ⟨es, runS⟩ := seedInit_replays base s a pcS textS liveS
  obtain ⟨_, runT⟩ := seedInit_replays base t b pcT textT liveT
  have shape : Crypto.SHA512.ARM64Ops = (.adr false .x9 0x820#64) :: Crypto.SHA512.ARM64Ops.drop 1 := by
    unfold Crypto.SHA512.ARM64Ops
    rfl
  have shared := (replay_public_after_transfer (outputs := [0#5, 9#5, 30#5])
    (shape ▸ runS) (shape ▸ runT) same (by decide +kernel) (by decide +kernel) (by decide +kernel)).1
  exact ⟨es, runS, shared.symm ▸ runT⟩

end Crypto.SHA512Block.ARM64
