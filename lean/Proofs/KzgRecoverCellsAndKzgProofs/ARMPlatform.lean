import Proofs.KzgRecoverCellsAndKzgProofs.ARMChain
import Proofs.BlsG2Uncompress.ARMPlatformScan

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 60000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Blocks
open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open Crypto.BlsG2Uncompress.ARM64 (keepsPlatform frame_checked Platform)
open Crypto.AES128CTR.ARM64 (RegisterFrame)
open Crypto.Poly1305.ARM64 (decodeAt routineImage)
open Crypto.KzgRecoverCellsAndKzgProofs.Image (arm64Instructions)
open Arm64
open Crypto.Baseline (Address)

theorem platformScan :
    (Calls.program .recover 0#64).code.length = 4 * 316 ∧
    ∀ i : Fin 316,
      ((decodeAt (Calls.program .recover) (4 * i.val)).map keepsPlatform).getD true = true := by
  decide +kernel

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

private theorem image_fetch (base pc : Address) :
    (Calls.program .recover base).fetch pc = Crypto.Poly1305.ARM64.decodeAt (Calls.program .recover) (pc - base).toNat := rfl

private theorem fetched_checked (base pc : Address) (op : Instr) (count : Nat)
    (size : (Calls.program .recover 0#64).code.length = 4 * count)
    (certificate : ∀ j : Fin count,
      ((Crypto.Poly1305.ARM64.decodeAt (Calls.program .recover) (4 * j.val)).map keepsPlatform).getD true = true)
    (fetched : (Calls.program .recover base).fetch pc = some op) : keepsPlatform op = true := by
  have ⟨aligned, fits⟩ := fetch_extent (Calls.program .recover base) pc op fetched
  change (pc - base).toNat % 4 = 0 at aligned
  change (pc - base).toNat < (Calls.program .recover 0#64).code.length at fits
  rw [size] at fits
  let j : Fin count := ⟨(pc - base).toNat / 4, by omega⟩
  have byteOffset : 4 * j.val = (pc - base).toNat := by change 4 * ((pc - base).toNat / 4) = _; omega
  have checked := certificate j
  have atSite := (image_fetch base pc).symm.trans fetched
  simpa only [byteOffset, atSite, Option.map_some, Option.getD_some] using checked

theorem platform {c : Context} {s t : State} {events}
    (path : Path c s events t) : Platform s t := by
  obtain ⟨size,cert⟩ := platformScan
  induction path with
  | nil => exact RegisterFrame.refl _ _
  | @step state _ op routine trace allowed running declared loaded rest later =>
    exact RegisterFrame.trans (frame_checked _ _ (fetched_checked c.base state.pc op 316 size cert declared)) later

#print axioms platformScan
#print axioms platform
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Blocks
