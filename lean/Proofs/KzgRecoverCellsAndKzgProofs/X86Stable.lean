import Proofs.KzgRecoverCellsAndKzgProofs.X86EntryPath

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Blocks
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Crypto.Kzg.BatchImages.X86_64
open Gate
open Range (low high)
variable {l : Layout} {v : Input} {s : Cpu} {c : Context}

attribute [local irreducible] pending

theorem Dispatch.args (h : Dispatch c l v s) :
    bank (screened s) = workArgs l s ∧
    (screened s).ms = none ∧
    (screened s).mem = spilled s := by
  obtain ⟨_,b,n,m,_⟩ := h.entry.checked h.enough
  have g := h.stage.entry
  unfold screened
  have eq : bank (runChecks (pending s)) = bank (pending s) := by
    unfold bank
    rw [(Gate.stack g).1]
  exact ⟨eq.trans b,(result g).2.2,(result g).2.1.trans m⟩

#print axioms Dispatch.args
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Blocks
