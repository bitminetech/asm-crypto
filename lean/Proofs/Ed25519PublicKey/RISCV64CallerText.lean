import Proofs.Ed25519PublicKey.RISCV64SharedText
import Proofs.Ed25519PublicKey.RISCV64EntryAdmission

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.ARM64.Imported (allPerm_true_iff read8_of_cell)
open Crypto.Keccak256 (byteLength)

theorem rootStub_replay (s : CPU) (call : PublicKeyEntryMemory s) :
    ∃ events, Replay publicKeyInstructions s.pc s (publicKeySaveCode ++ publicKeyExpandCall) events
      (publicKeyExpandEntry s) := by
  have save := publicKeySave_fromEntry s call
  have expand := publicKeyExpandCall_fromEntry s call
  have full : CodeGrants publicKeyInstructions s.pc s := by
    refine ⟨call.pcEven, ?_⟩
    apply (allPerm_true_iff _ _ _ _).mpr
    intro j inside
    have length : byteLength publicKeyInstructions ≤ 96 := by decide +kernel
    exact (allPerm_true_iff _ _ _ _).mp call.executable j (by omega)
  have right : DataGrants (publicKeySaveCode ++ publicKeyExpandCall) s := by
    apply (dataGrants_append _ _ _).mpr
    exact ⟨save.grants, expand.grants⟩
  have checked : checkFragment publicKeyInstructions 0 (publicKeySaveCode ++ publicKeyExpandCall) = true := by
    decide +kernel
  have trace := fragment_replay checked (by simp) call.text full right
  have same : execute (publicKeySaveCode ++ publicKeyExpandCall) s = publicKeyExpandEntry s := by
    rw [execute_append]
    rfl
  rwa [same] at trace

theorem callerText_atExpandEntry {image : List (Array UInt8)} {address : Addr} {bytes : Nat}
    {s : CPU} (caller : PublicKeyEntryMemory s) (text : CallerText image address bytes s) :
    CallerText image address bytes (publicKeyExpandEntry s) := by
  obtain ⟨_, path⟩ := rootStub_replay s caller
  exact text.replay path

end Crypto.Ed25519.PublicKey.RISCV64
