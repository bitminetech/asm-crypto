import Proofs.BlsAggregate.RISCVLaunch
import Proofs.BlsAggregate.RISCVStoreFrame
import Proofs.BlsG2Uncompress.RISCVZeroReplay

namespace Crypto.BlsAggregate.RISCV64

open Crypto.P256.ModAdd.RISCV64.Linked (Replay Loaded)
open Crypto.BlsAggregate.Image (riscvInstructions)
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.AES128CTR.RISCV64 (Op)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.ARM64.Imported (read8_of_cell)
open Crypto.Keccak256 (byteLength)

private theorem maintain {bytes : List (Array UInt8)} {base : Addr} {s : CPU} {op : Op}
    (text : CodeGrants bytes base s) (image : Loaded bytes base s.mem)
    (grants : (op.accesses s).all (Access.permitted s.mem) = true) :
    CodeGrants bytes base (op.step s) ∧ Loaded bytes base (op.step s).mem := by
  have keep := Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm (op.permissions s) (·.x) base (byteLength bytes)
  refine ⟨⟨text.align, by simpa only [Arm64.Memory.canExec, keep] using text.executable⟩, ?_⟩
  intro i fits
  have enabled := (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp text.executable i fits
  have same := op.protected_cell s (base + BitVec.ofNat 64 i) grants (by simp [enabled])
  exact (congrArg UInt8.ofBitVec (read8_of_cell _ same)).trans (image i fits)


theorem keeps_code {base : Addr} {s t : CPU} {events : List (List Access)}
    (run : Replay riscvInstructions base s events t) (image : Loaded riscvInstructions base s.mem)
    (entry : CodeGrants riscvInstructions base s) :
    Loaded riscvInstructions base t.mem ∧ CodeGrants riscvInstructions base t := by
  induction run with
  | nil => exact ⟨image, entry⟩
  | @step s t op events fetched grants tail ih =>
    obtain ⟨perm, loaded⟩ := maintain (op := op) entry image grants
    exact ih loaded perm

#print axioms keeps_code

end Crypto.BlsAggregate.RISCV64
