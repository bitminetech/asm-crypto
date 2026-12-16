import Proofs.BlsClearCofactor.RISCVSailImages
import Proofs.X25519Invert.RISCV64Platform

namespace Crypto.BlsClearCofactor.RISCV64
open Crypto.RISCV64 (CPU Reg Access)
open Crypto.ARM64.Imported (address_reconstruct)
open Crypto.X25519.Invert.RISCV64 (Op)
set_option maxRecDepth 19000
set_option maxHeartbeats 10000000

private theorem image_platform (entry : CPU) (image : FullImage) (r : Reg)
    (platform : r = 3#5 ∨ r = 4#5) :
    ((linkedAt entry).bytes image).all (fun chunk =>
      ((linkedAt entry).decoder image chunk).any
        (fun op => decide (op.registerTarget ≠ some r))) = true := by
  cases image with
  | main => rcases platform with rfl|rfl <;> dsimp only [linkedAt] <;> decide +kernel
  | child i =>
    change ((BlsG2MulNegX.RISCV64.linkedAt (anchor entry)).bytes i).all (fun chunk =>
      ((BlsG2MulNegX.RISCV64.linkedAt (anchor entry)).decoder i chunk).any
        (fun op => decide (op.registerTarget ≠ some r))) = true
    cases i with
    | mul j => exact BlsG2Mul.Standard.RISCV64.image_platform (arithmetic entry) j r platform
    | fp j => rcases platform with rfl|rfl <;> cases j <;>
        dsimp only [BlsG2MulNegX.RISCV64.linkedAt,BlsG2MulNegX.RISCV64.decodeChild] <;> decide +kernel
    | main | neg => rcases platform with rfl|rfl <;>
        dsimp only [BlsG2MulNegX.RISCV64.linkedAt] <;> decide +kernel

theorem replay_platform (entry s out : CPU) {events : List (List Access)}
    (run : Crypto.RISCV64.Linked.Replay (linkedAt entry) s events out)
    (code : Crypto.RISCV64.Linked.Loaded (linkedAt entry) s.mem)
    (r : Reg) (platform : r = 3#5 ∨ r = 4#5) : out.reg r = s.reg r := by
  induction run with
  | nil => rfl
  | @step cur out image op events fetched grants _ ih =>
    let off := (cur.pc - (linkedAt entry).address image).toNat
    have pc : cur.pc = (linkedAt entry).address image + BitVec.ofNat 64 off :=
      (address_reconstruct _ _).symm
    obtain ⟨expected, parsed, _⟩ := Option.bind_eq_some_iff.mp fetched
    have same := Option.some.inj (((linkedAt entry).fetch_loaded code pc
      (cur.pc - (linkedAt entry).address image).isLt parsed).symm.trans fetched)
    subst expected
    obtain ⟨site⟩ := (linkedAt entry).decoded_bytes parsed
    have member := (congrArg (site.bytes ∈ ·) site.partition).mpr (List.mem_append_right _ List.mem_cons_self)
    have checked := List.all_eq_true.mp (image_platform entry image r platform) site.bytes member
    rw [site.decoded] at checked
    have safe : op.registerTarget ≠ some r := of_decide_eq_true checked
    exact (ih (code.after_step grants)).trans (op.keeps_register cur r safe)

#print axioms replay_platform
end Crypto.BlsClearCofactor.RISCV64
