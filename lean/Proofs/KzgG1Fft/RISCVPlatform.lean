import Proofs.KzgG1Fft.RISCVSailTransfer
import Proofs.X25519Invert.RISCV64Platform

namespace Crypto.Kzg.G1Fft.RISCV64
open Crypto.RISCV64 (CPU Reg Access)
open Crypto.ARM64.Imported (address_reconstruct)
open Crypto.X25519.Invert.RISCV64 (Op)
set_option maxRecDepth 19000
set_option maxHeartbeats 10000000

private theorem image_platform (entry : CPU) (image : Piece) (r : Reg)
    (platform : r = 3#5 ∨ r = 4#5) :
    ((images entry).bytes image).all (fun chunk =>
      ((images entry).decoder image chunk).any
        (fun op => decide (op.registerTarget ≠ some r))) = true := by
  rcases platform with rfl | rfl <;> cases image with
    | group i =>
      cases i with
      | main => dsimp only [images,Crypto.BlsG1Mul.Standard.RISCV64.imagesAt] <;> decide +kernel
      | add c | double c =>
        cases c <;> dsimp only [images,Crypto.BlsG1Mul.Standard.RISCV64.imagesAt,
          Crypto.BlsG1Mul.Standard.RISCV64.decodeChild] <;> decide +kernel
    | _ => dsimp only [images] <;> decide +kernel

theorem replay_platform (entry s out : CPU) {events : List (List Access)}
    (run : Crypto.RISCV64.Linked.Replay (images entry) s events out)
    (code : Crypto.RISCV64.Linked.Loaded (images entry) s.mem)
    (r : Reg) (platform : r = 3#5 ∨ r = 4#5) : out.reg r = s.reg r := by
  induction run with
  | nil => rfl
  | @step cur out image op events fetched grants _ ih =>
    let off := (cur.pc - (images entry).address image).toNat
    have pc : cur.pc = (images entry).address image + BitVec.ofNat 64 off :=
      (address_reconstruct _ _).symm
    obtain ⟨expected, parsed, _⟩ := Option.bind_eq_some_iff.mp fetched
    have same := Option.some.inj (((images entry).fetch_loaded code pc
      (cur.pc - (images entry).address image).isLt parsed).symm.trans fetched)
    subst expected
    obtain ⟨site⟩ := (images entry).decoded_bytes parsed
    have member := (congrArg (site.bytes ∈ ·) site.partition).mpr (List.mem_append_right _ List.mem_cons_self)
    have checked := List.all_eq_true.mp (image_platform entry image r platform) site.bytes member
    rw [site.decoded] at checked
    have safe : op.registerTarget ≠ some r := of_decide_eq_true checked
    exact (ih (code.after_step grants)).trans (op.keeps_register cur r safe)

#print axioms replay_platform
end Crypto.Kzg.G1Fft.RISCV64
