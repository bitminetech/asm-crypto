import Proofs.Secp256k1PointAffine.RISCVLinked
import Proofs.X25519Invert.RISCV64Platform

namespace Crypto.Secp256k1.PointAffine.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.RISCV64.Linked (Images Loaded Replay)
open Crypto.X25519.Invert.RISCV64 (Op)
open Crypto.ARM64.Imported (address_reconstruct)

private def targetClear (reg : Reg) (decode : Array UInt8 → Option Op) (bytes : Array UInt8) : Bool :=
  match decode bytes with
  | none => true
  | some op => decide (op.registerTarget ≠ some reg)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem checked_image (r : Image) (reg : Reg) (stable : reg = 3#5 ∨ reg = 4#5) :
    (((imagesAt 0).bytes r).all (targetClear reg ((imagesAt 0).decoder r))) = true := by
  rcases stable with rfl | rfl <;> cases r
  all_goals first | decide +kernel | (rename_i child; cases child <;> decide +kernel)

private theorem image_keeps {base : Addr} (r : Image) (reg : Reg) (stable : reg = 3#5 ∨ reg = 4#5) :
    (((imagesAt base).bytes r).all (targetClear reg ((imagesAt base).decoder r))) = true := by
  cases r
  · exact checked_image .wrapper reg stable
  · exact checked_image (.leaf _) reg stable

private theorem decoded_keeps {base : Addr} {r : Image} {off : Nat} {op : Op} (parsed : (imagesAt base).decode r off = some op)
    (reg : Reg) (stable : reg = 3#5 ∨ reg = 4#5) : op.registerTarget ≠ some reg := by
  obtain ⟨site⟩ := (imagesAt base).decoded_bytes parsed
  have member := (congrArg (site.bytes ∈ ·) site.partition).mpr (List.mem_append_right _ List.mem_cons_self)
  have seen := List.all_eq_true.mp (image_keeps r reg stable) _ member
  simpa only [targetClear, site.decoded, decide_eq_true_eq] using seen

theorem linked_platform {base : Addr} {s t : CPU} {events : List (List Access)}
    (run : Replay (imagesAt base) s events t) (code : Loaded (imagesAt base) s.mem) (reg : Reg)
    (stable : reg = 3#5 ∨ reg = 4#5) : t.reg reg = s.reg reg := by
  induction run with
  | nil => rfl
  | @step s t r op rest fetched grants _ ih =>
    let address := (imagesAt base).address r
    let off := (s.pc - address).toNat
    have position : s.pc = address + BitVec.ofNat 64 off := (address_reconstruct _ _).symm
    obtain ⟨expected, parsed, _⟩ := Option.bind_eq_some_iff.mp fetched
    have same := Option.some.inj ((Images.fetch_loaded code position (s.pc - address).isLt parsed).symm.trans fetched)
    subst expected
    exact (ih (code.after_step grants)).trans (op.keeps_register s reg (decoded_keeps parsed reg stable))

end Crypto.Secp256k1.PointAffine.RISCV64
