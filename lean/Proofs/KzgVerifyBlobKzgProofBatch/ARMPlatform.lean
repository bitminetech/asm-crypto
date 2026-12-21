import Proofs.KzgVerifyBlobKzgProofBatch.ARMPlatformScan

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 60000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Dispatch (Placement)
open Crypto.Baseline (Address)
open Arm64
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.AES128CTR.ARM64 (RegisterFrame)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.BlsG2Uncompress.ARM64 (keepsPlatform frame_checked Platform)
open Crypto.Kzg.VerifyImpl.ARM64.Stages (Fixed)

private theorem framed (s : State) (op : Instr) (h : checked op = true) :
    Platform s (execute op s) := by
  rcases Bool.or_eq_true_iff.mp h with ordinary | literal
  · exact frame_checked s op ordinary
  cases of_decide_eq_true literal
  simp (config := {decide := true}) only [execute, execInstWithSvc, execLdrLit]
  repeat' split
  all_goals
    refine ⟨?_,rfl,rfl,rfl⟩
    intro r keep
    have eq : r = 18#5 := BitVec.eq_of_toNat_eq (beq_iff_eq.mp keep)
    rw [eq]
    rfl

private theorem fetch_extent (program : Program) (pc : Address) (op : Instr)
    (fetched : program.fetch pc = some op) :
    let off := (pc - program.base).toNat
    off % 4 = 0 ∧ off < program.code.length := by
  unfold Program.fetch Program.readWordOff at fetched
  split at fetched
  · cases fetched
  · split at fetched
    · cases fetched
    · rename_i multiple
      dsimp only
      refine ⟨Classical.not_not.mp multiple, ?_⟩
      by_contra! past
      have empty := List.drop_eq_nil_iff.mpr past
      simp only [empty, Option.bind_none] at fetched
      cases fetched

private theorem image_fetch (p : Placement) (base pc : Address) :
    (Calls.program p base).fetch pc = Crypto.Poly1305.ARM64.decodeAt (Calls.program p) (pc - base).toNat := rfl

private theorem fetched_checked (p : Placement) (base pc : Address) (op : Instr) (count : Nat)
    (size : (Calls.program p 0#64).code.length = 4 * count)
    (certificate : ∀ j : Fin count,
      ((Crypto.Poly1305.ARM64.decodeAt (Calls.program p) (4 * j.val)).map checked).getD true = true)
    (fetched : (Calls.program p base).fetch pc = some op) : checked op = true := by
  have ⟨aligned, fits⟩ := fetch_extent (Calls.program p base) pc op fetched
  change (pc - base).toNat % 4 = 0 at aligned
  change (pc - base).toNat < (Calls.program p 0#64).code.length at fits
  rw [size] at fits
  let j : Fin count := ⟨(pc - base).toNat / 4, by omega⟩
  have byteOffset : 4 * j.val = (pc - base).toNat := by change 4 * ((pc - base).toNat / 4) = _; omega
  have checked := certificate j
  have atSite := (image_fetch p base pc).symm.trans fetched
  simpa only [byteOffset, atSite, Option.map_some, Option.getD_some] using checked

theorem platform {p : Placement} {base : Address} {s t : State} {events}
    (path : LinkedExecution (fun _ : Unit => Calls.program p base) s events t)
    (placed : p ∈ arm64ShaCalls) : Platform s t := by
  obtain ⟨size,cert⟩ := certificate p placed
  induction path with
  | nil => exact RegisterFrame.refl _ _
  | @step state _ op routine trace allowed running declared loaded rest later =>
    exact RegisterFrame.trans (framed _ _ (fetched_checked p base state.pc op 402 size cert declared)) later

#print axioms platform
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native
