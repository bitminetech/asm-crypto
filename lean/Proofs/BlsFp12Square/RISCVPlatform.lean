import Proofs.BlsFp12Square.RISCVLinked
import Proofs.AES128CTR.RISCV64RegisterFrame

namespace Crypto.BlsFp12Square.RISCV64

open Crypto.RISCV64 (CPU Reg Access)
open Crypto.AES128CTR.RISCV64 (Op decodeChunk)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay fetch_instruction decoded_bytes)

def platformByte (bytes : Array UInt8) : Bool :=
  (decodeChunk bytes).any (fun op => decide (op.registerTarget ≠ some 3#5 ∧ op.registerTarget ≠ some 4#5))

set_option maxRecDepth 21000 in
set_option maxHeartbeats 4000000 in
theorem image_platform (image : Image) : image.bytes.all platformByte = true := by
  cases image with
  | wrapper => decide +kernel
  | multiply child =>
    cases child with
    | wrapper => decide +kernel
    | multiply nested => cases nested <;> decide +kernel
    | addition nested => cases nested <;> decide +kernel
    | subtract nested => cases nested <;> decide +kernel
    | nonresidue nested => cases nested <;> decide +kernel
  | addition child => cases child <;> decide +kernel
  | subtract child => cases child <;> decide +kernel
  | rotation child =>
    cases child with
    | wrapper => decide +kernel
    | child nested => cases nested <;> decide +kernel

private theorem replay_platform {start s out : CPU} {events : List (List Access)} {image : Image}
    (replay : Replay image.bytes (image.addr start) s events out) (placed : Placed start s)
    (r : Reg) (h : r = 3#5 ∨ r = 4#5) : out.reg r = s.reg r := by
  induction replay with
  | nil => rfl
  | @step s out op events fetched allowed rest ih =>
    obtain ⟨decoded⟩ := decoded_bytes (fetch_instruction (placed.image image) fetched)
    have member : decoded.bytes ∈ image.bytes := by
      exact (congrArg (fun bs => decoded.bytes ∈ bs) decoded.partition).mpr
        (List.mem_append_right _ List.mem_cons_self)
    have safe := List.all_eq_true.mp (image_platform image) _ member
    unfold platformByte at safe
    rw [decoded.decoded] at safe
    have keep : op.registerTarget ≠ some 3#5 ∧ op.registerTarget ≠ some 4#5 :=
      of_decide_eq_true safe
    have one : Path start s (op.accesses s :: []) (op.step s) :=
      .segment image (.step fetched allowed (.nil _)) (.nil _)
    have target : op.registerTarget ≠ some r := by rcases h with rfl | rfl; exact keep.1; exact keep.2
    exact (ih (one.keeps_placed placed)).trans (op.keeps_register s r target)

theorem Path.platform {start s out : CPU} {events : List (List Access)}
    (path : Path start s events out) (placed : Placed start s) (r : Reg) (h : r = 3#5 ∨ r = 4#5) :
    out.reg r = s.reg r := by
  induction path with
  | nil => rfl
  | segment image front back ih =>
    have one : Path start _ (_ ++ []) _ := .segment image front (.nil _)
    exact (ih (one.keeps_placed placed)).trans (replay_platform front placed r h)

end Crypto.BlsFp12Square.RISCV64
