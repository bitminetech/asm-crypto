import Proofs.Secp256k1ECDH.RISCVLinked
import Proofs.X25519Invert.RISCV64Platform

namespace Crypto.Secp256k1.ECDH.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.RISCV64.Linked (Replay Loaded Images)
open Crypto.X25519.Invert.RISCV64 (Op)
open Crypto.ARM64.Imported (address_reconstruct)

set_option maxRecDepth 24000
set_option maxHeartbeats 17000000

private theorem image_keeps {base : Addr} (image : Image) {reg : Reg} (platform : reg = 3#5 ∨ reg = 4#5)
    {off : Nat} {op : Op} (decoded : (imagesAt base).decode image off = some op) : op.registerTarget ≠ some reg := by
  have checked : ((imagesAt base).bytes image).all (fun bytes => match (imagesAt base).decoder image bytes with
      | none => true
      | some instruction => decide (instruction.registerTarget ≠ some reg)) = true := by
    change ((imagesAt 0).bytes image).all (fun bytes => match (imagesAt 0).decoder image bytes with
      | none => true
      | some instruction => decide (instruction.registerTarget ≠ some reg)) = true
    rcases platform with rfl | rfl <;> cases image with
    | main => decide +kernel
    | lift child =>
      cases child with
      | wrapper | power => decide +kernel
      | field kind => cases kind <;> decide +kernel
    | multiply child =>
      cases child with
      | main => decide +kernel
      | add r | double r =>
        cases r with
        | parent => decide +kernel
        | field kind => cases kind <;> decide +kernel
    | affine child =>
      cases child with
      | wrapper => decide +kernel
      | leaf r => cases r <;> decide +kernel
  obtain ⟨site⟩ := (imagesAt base).decoded_bytes decoded
  have member : site.bytes ∈ (imagesAt base).bytes image := (congrArg (site.bytes ∈ ·) site.partition).mpr
    (List.mem_append_right _ List.mem_cons_self)
  have good := List.all_eq_true.mp checked site.bytes member
  rw [site.decoded] at good
  exact of_decide_eq_true good

theorem keeps_platform {base : Addr} {s t : CPU} {events}
    (run : Replay (imagesAt base) s events t) (code : Loaded (imagesAt base) s.mem)
    (reg : Reg) (platform : reg = 3#5 ∨ reg = 4#5) : t.reg reg = s.reg reg := by
  induction run with
  | nil => rfl
  | @step s out image op events fetched grants _ ih =>
    let off := (s.pc - (imagesAt base).address image).toNat
    obtain ⟨expected, parsed, _⟩ := Option.bind_eq_some_iff.mp fetched
    have pc : s.pc = (imagesAt base).address image + BitVec.ofNat 64 off := (address_reconstruct _ _).symm
    have eq := Option.some.inj (((imagesAt base).fetch_loaded code pc (BitVec.isLt _) parsed).symm.trans fetched)
    subst expected
    exact (ih (code.after_step grants)).trans (op.keeps_register s reg (image_keeps image platform parsed))

end Crypto.Secp256k1.ECDH.RISCV64
