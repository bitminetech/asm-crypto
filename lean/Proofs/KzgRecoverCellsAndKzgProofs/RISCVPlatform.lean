import Proofs.KzgVerifyCellKzgProofBatch.RISCVPlaced
import Proofs.KzgRecoverCellsAndKzgProofs.RISCVCode
import Proofs.KzgVerifyImpl.RISCVAmbient
import Proofs.KzgVerifyImpl.RISCVPlatform
import Proofs.BlsG2Uncompress.RISCVWalk
import Proofs.BlsXmd.RISCVFrame

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 30000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Native
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Crypto.RISCV64.SailPort
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.AES128CTR.RISCV64 (Op decodeChunk)
open Crypto.Keccak256 (byteLength decodeSequence instructionAt decodedBytes)
open Crypto.BlsG2Uncompress.RISCV64 (TextImage Stable Walk)
open Crypto.Kzg.VerifyImpl.RISCV64 (safeTarget)
open Crypto.BlsXmd.RISCV64 (Plain)
open Calls (bytes locate fetchAt)

theorem checked :
    ((decodeSequence decodeChunk Op.width (byteLength (bytes .recover)) 0 (bytes .recover)).getD []).all
      (fun site => safeTarget site.2) = true := by
  decide +kernel

theorem platform {base : Addr} {s t : CPU} {ops : List (List Access)}
    (path : Placed.Path .recover base s ops t)
    (image : TextImage (bytes .recover) base s) : Plain s t := by
  induction path with
  | nil => exact ⟨rfl,rfl⟩
  | @step s t op events fetch grants tail ih =>
    have cert := checked
    unfold fetchAt at fetch
    obtain ⟨code,decoded,exactOp⟩ := Option.bind_eq_some_iff.mp fetch
    unfold locate instructionAt at decoded
    obtain ⟨sites,scanned,found⟩ := Option.bind_eq_some_iff.mp decoded
    obtain ⟨pair,selected,eq⟩ := Option.bind_eq_some_iff.mp found
    have pairEq : pair = ((s.pc - base).toNat,code) :=
      Prod.ext (by simpa using List.find?_some selected) (Option.some.inj eq)
    have present := List.mem_of_find?_eq_some selected
    rw [pairEq] at present
    rw [scanned] at cert
    have valid : safeTarget code = true := List.all_eq_true.mp cert _ present
    obtain ⟨gp,tp⟩ := of_decide_eq_true valid
    obtain ⟨dec⟩ := decodedBytes scanned present
    have pos : base + BitVec.ofNat 64 (s.pc - base).toNat = s.pc := by
      rw [BitVec.ofNat_toNat]
      bv_omega
    have actual := dec.fetch_code (show Crypto.Keccak256.CodeLoaded (Calls.readCode s) base (bytes .recover) from image.loaded)
    rw [pos] at actual
    have same : code = op := Option.some.inj (actual.symm.trans exactOp)
    subst code
    have step : Stable s (op.step s) :=
      ⟨funext (op.permissions s),op.keeps_read s,fun q => op.protected_cell s q grants⟩
    exact Plain.trans ⟨op.keeps_register s _ gp,op.keeps_register s _ tp⟩ (ih (image.advance step))

theorem wrapper {base : Addr} {s t : CPU} {e : List (List Access)}
    (run : Placed.Path .recover base s e t)
    (image : TextImage (bytes .recover) base s) : Walk s e t := by
  refine .scalar (base := base) image ⟨by decide +kernel,wrapper_sail⟩ ?_
  clear image
  induction run with
  | nil => exact .nil _
  | @step a b op tail fetch grant _ ih => exact .step (op := op) fetch grant ih

#print axioms wrapper
#print axioms checked
#print axioms platform
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Native
