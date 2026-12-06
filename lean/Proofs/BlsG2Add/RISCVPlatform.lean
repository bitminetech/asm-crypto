import Proofs.BlsG2Add.RISCVLinked
import Proofs.AES128CTR.RISCV64RegisterFrame

set_option autoImplicit false
set_option maxRecDepth 19000

namespace Crypto.BlsG2Add.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Access)
open Crypto.AES128CTR.RISCV64 (Op decodeChunk)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay fetch Loaded decoded_bytes fetch_instruction)

private def platformByte (bytes : Array UInt8) : Bool :=
  (decodeChunk bytes).any (fun op => decide (op.registerTarget ≠ some 3#5 ∧ op.registerTarget ≠ some 4#5))

private theorem keeps_platform_bytes (img : Image) : img.bytes.all platformByte = true := by
  cases img with
  | wrapper => decide +kernel
  | child i => cases i with
    | wrapper => decide +kernel
    | multiply j | addition j | subtract j | square j => cases j <;> decide +kernel

private theorem fetch_target {initial s : CPU} {image : Image} {op : Op}
    (places : Placed initial s) (seen : fetch image.bytes (image.addr initial) s = some op)
    (r : Reg) (h : r = 3#5 ∨ r = 4#5) : op.registerTarget ≠ some r := by
  obtain ⟨item⟩ := decoded_bytes (fetch_instruction (places.image image) seen)
  have member : item.bytes ∈ image.bytes :=
    (congrArg (fun ls => item.bytes ∈ ls) item.partition).mpr (List.mem_append_right _ List.mem_cons_self)
  have safe := List.all_eq_true.mp (keeps_platform_bytes image) _ member
  unfold platformByte at safe
  rw [item.decoded] at safe
  have both : op.registerTarget ≠ some 3#5 ∧ op.registerTarget ≠ some 4#5 := of_decide_eq_true safe
  rcases h with rfl | rfl
  · exact both.1
  · exact both.2

theorem Path.platform {initial s t : CPU} {events : List (List Access)} (p : Path initial s events t)
    (places : Placed initial s) (r : Reg) (h : r = 3#5 ∨ r = 4#5) : t.reg r = s.reg r := by
  have segment {image : Image} {s t : CPU} {trace : List (List Access)}
      (walk : Replay image.bytes (image.addr initial) s trace t) (starting : Placed initial s) :
      t.reg r = s.reg r := by
    induction walk with
    | nil => rfl
    | @step cur _ op _ fetched allowed _ ih =>
      have phase : Path initial cur [op.accesses cur] (op.step cur) :=
        Path.segment image (.step fetched allowed (.nil _)) (.nil _)
      exact (ih (phase.keeps_placed starting)).trans (op.keeps_register _ _ (fetch_target starting fetched r h))
  induction p with
  | nil => rfl
  | segment image first _ ih =>
    exact (ih ((Path.segment image first (.nil _)).keeps_placed places)).trans (segment first places)

end Crypto.BlsG2Add.RISCV64
