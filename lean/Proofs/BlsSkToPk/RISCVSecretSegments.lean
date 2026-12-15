import Proofs.BlsSkToPk.RISCVInput

namespace Crypto.BlsSkToPk.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Images Loaded Replay checkFragment fragment_replay)
open Crypto.Poly1305.RISCV64 (Op CodeGrants DataGrants)
open Crypto.Secp256k1.PointMul.RISCV64 (liftPoly execute_liftPoly grants_liftPoly)
open Crypto.X25519.Invert.RISCV64 (observations)
open Crypto.BlsSecretKey.RISCV64 (entryCode compareCode instructions)

set_option maxRecDepth 27000
set_option maxHeartbeats 18000000

private def keyImages : Images Part where
  bytes := fun _ => instructions
  address := fun _ => 0
  decoder := fun _ => Crypto.P256.PointMul.RISCV64.decodeChunk

theorem secret_fragments (s : CPU) :
    checkFragment (imagesAt s) .secret 0 (liftPoly entryCode) = true ∧
    checkFragment (imagesAt s) .secret 322 (liftPoly compareCode) = true ∧
    checkFragment (imagesAt s) .secret 410 (liftPoly BlsSecretKey.RISCV64.success) = true ∧
    checkFragment (imagesAt s) .secret 422 (liftPoly BlsSecretKey.RISCV64.failure) = true := by
  change checkFragment keyImages .secret 0 (liftPoly entryCode) = true ∧
    checkFragment keyImages .secret 322 (liftPoly compareCode) = true ∧
    checkFragment keyImages .secret 410 (liftPoly BlsSecretKey.RISCV64.success) = true ∧
    checkFragment keyImages .secret 422 (liftPoly BlsSecretKey.RISCV64.failure) = true
  decide +kernel

theorem poly_data {base : Addr} {s t : CPU} {ops : List Op} {events : List (List Access)}
    (run : Crypto.Poly1305.RISCV64.Replay instructions base s ops events t) :
    DataGrants ops s ∧ observations (liftPoly ops) s = events ∧ Crypto.Poly1305.RISCV64.execute ops s = t := by
  induction run with
  | nil => exact ⟨trivial,rfl,rfl⟩
  | @step s t op code tail fetched rights next ih =>
    refine ⟨⟨?_,ih.1⟩,congrArg (List.cons (op.accesses s)) ih.2.1,ih.2.2⟩
    exact List.all_eq_true.mpr fun a member => List.all_eq_true.mp rights a (List.mem_of_mem_drop member)

theorem secret_segment {entry s t : CPU} {ops : List Op} {events : List (List Access)} {off : Nat}
    (check : checkFragment (imagesAt entry) .secret off (liftPoly ops) = true)
    (pos : s.pc = secretBase entry.pc + BitVec.ofNat 64 off)
    (code : Loaded (imagesAt entry) s.mem)
    (exec : CodeGrants instructions (secretBase entry.pc) s)
    (run : Crypto.Poly1305.RISCV64.Replay instructions (secretBase entry.pc) s ops events t) :
    Replay (imagesAt entry) s events t := by
  obtain ⟨grants,obs,done⟩ := poly_data run
  have result := fragment_replay check pos code exec (grants_liftPoly _ _ grants)
  rwa [execute_liftPoly,obs,done] at result

end Crypto.BlsSkToPk.RISCV64
