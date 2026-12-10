import Proofs.BlsG1Add.RISCVStandardDecode
import Proofs.BlsG1Add.RISCVDecode
import Proofs.BlsG1Double.RISCVStandardLinked
import Proofs.BlsFpAdd.RISCVPath
import Proofs.BlsFpSub.RISCVPath
import Proofs.BlsFp2Mul.RISCVSail

namespace Crypto.BlsG1Add.Standard.RISCV64

open Crypto.BlsG1Add.RISCV64
open Crypto.RISCV64 (CPU Addr Reg Access Memory)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations runDecoded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay Loaded fragment_replay CheckedSailImage)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (allPerm_true_iff read8_of_cell)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (Region)

inductive Image where
  | wrapper | subtract | addition | montgomery | double | selector

def Image.bytes : Image → List (Array UInt8)
  | .wrapper => Crypto.BlsG1Add.StandardImage.riscvInstructions
  | .selector => riscvSelectInstructions
  | .double => BlsG1Double.StandardImage.riscvInstructions
  | .subtract => Crypto.BlsFpSub.StandardImage.riscvInstructions
  | .addition => Crypto.BlsFpAdd.StandardImage.riscvInstructions
  | .montgomery => Crypto.BlsFpMul.Standard.riscvInstructions

def Image.addr (s : CPU) : Image → Addr
  | .wrapper => s.pc
  | .selector => s.pc + BitVec.ofInt 64 Crypto.BlsG1Add.StandardImage.riscvSelectDelta
  | .double => s.pc + BitVec.ofInt 64 Crypto.BlsG1Add.StandardImage.riscvDoubleDelta
  | .subtract => s.pc + BitVec.ofInt 64 Crypto.BlsG1Add.StandardImage.riscvSubDelta
  | .addition => s.pc + BitVec.ofInt 64 Crypto.BlsG1Add.StandardImage.riscvAddDelta
  | .montgomery => s.pc + BitVec.ofInt 64 Crypto.BlsG1Add.StandardImage.riscvMulDelta

theorem Image.verified (image : Image) : CheckedSailImage image.bytes := by
  cases image with
  | wrapper => exact wrapper_sail
  | selector => exact selector_sail
  | double => exact BlsG1Double.Standard.RISCV64.wrapper_sail
  | subtract => exact Crypto.BlsFpSub.RISCV64.Standard.sail_image
  | addition => exact Crypto.BlsFpAdd.RISCV64.Standard.sail_image
  | montgomery => exact BlsG1Double.Standard.RISCV64.standard_multiplication_sail

structure Placed (s curr : CPU) : Prop where
  image : ∀ r : Image, Loaded r.bytes (r.addr s) curr.mem
  exec : ∀ r : Image, curr.mem.canExec (r.addr s) (byteLength r.bytes + 2) = true
  even : ∀ r : Image, (r.addr s).toNat % 2 = 0

private theorem Placed.grants {s curr : CPU} (places : Placed s curr) (r : Image) :
    CodeGrants r.bytes (r.addr s) curr := by
  refine ⟨places.even r, (allPerm_true_iff _ _ _ _).mpr ?_⟩
  intro i hi
  exact (allPerm_true_iff _ _ _ _).mp (places.exec r) i (by omega)

private theorem Placed.advance (s curr : CPU) (places : Placed s curr) (op : Op)
    (grants : (op.accesses curr).all (Access.permitted curr.mem) = true) : Placed s (op.step curr) := by
  refine ⟨?_, ?_, places.even⟩
  · intro r i hi
    have pinned := (allPerm_true_iff _ _ _ _).mp (places.exec r) i (by omega)
    change (curr.mem.perm (r.addr s + BitVec.ofNat 64 i)).x = true at pinned
    have untouched := op.protected_cell curr (r.addr s + BitVec.ofNat 64 i) grants (by simp [pinned])
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ untouched)).trans (places.image r i hi)
  · intro r
    simp only [Arm64.Memory.canExec, allPerm_eq_of_perm (op.permissions curr) (·.x)]
    exact places.exec r

private theorem segment_keeps_placed {bytes : List (Array UInt8)} {addr : Addr} {s curr out : CPU}
    {events : List (List Access)} (segment : Replay bytes addr curr events out) (placed : Placed s curr) :
    Placed s out := by
  induction segment with
  | nil => exact placed
  | step _ allowed _ ih => exact ih (placed.advance _ _ _ allowed)

inductive Path (s : CPU) : CPU → List (List Access) → CPU → Prop where
  | nil (curr : CPU) : Path s curr [] curr
  | segment {curr next out : CPU} {e es : List (List Access)}
      (image : Image) (segment : Replay image.bytes (image.addr s) curr e next)
      (tail : Path s next es out) : Path s curr (e ++ es) out

theorem Path.keeps_placed {s curr out : CPU} {events : List (List Access)} (run : Path s curr events out)
    (placed : Placed s curr) : Placed s out := by
  induction run with
  | nil => exact placed
  | segment _ one _ ih => exact ih (segment_keeps_placed one placed)

theorem Path.append {s curr mid out : CPU} {first last : List (List Access)}
    (front : Path s curr first mid) (suffix : Path s mid last out) : Path s curr (first ++ last) out := by
  induction front with
  | nil => exact suffix
  | segment image one _ ih => simpa only [List.append_assoc] using Path.segment image one (ih suffix)

theorem Path.one {start curr : CPU} (places : Placed start curr) (image : Image)
    {off : Nat} {ops : List Op} (checked : Crypto.P256.ModAdd.RISCV64.Linked.checkFragment image.bytes off ops = true)
    (pc : curr.pc = image.addr start + BitVec.ofNat 64 off) (data : DataGrants ops curr) :
    Path start curr (observations ops curr) (runDecoded ops curr) := by
  rw [← List.append_nil (observations ops curr)]
  exact Path.segment image
    (fragment_replay checked pc (places.image image) (places.grants image) data) (.nil _)

theorem Path.leaf {start curr next : CPU} (image : Image) {events : List (List Access)}
    (segment : Replay image.bytes (image.addr start) curr events next) :
    Path start curr events next := by
  rw [← List.append_nil events]
  exact Path.segment image segment (.nil _)

def doubleOrigin (s : CPU) : CPU := {s with pc := Image.double.addr s}

def childImage : BlsG1Double.Standard.RISCV64.Image → Image
  | .wrapper => .double
  | .subtract => .subtract
  | .addition => .addition
  | .montgomery => .montgomery

theorem child_address (s : CPU) (r : BlsG1Double.Standard.RISCV64.Image) :
    (childImage r).addr s = r.addr (doubleOrigin s) := by
  cases r
  · rfl
  all_goals
    simp only [Image.addr, childImage, doubleOrigin, BlsG1Double.Standard.RISCV64.Image.addr, BitVec.add_assoc]
    congr 1

theorem lift_double {s curr next : CPU} {events : List (List Access)}
    (run : BlsG1Double.Standard.RISCV64.Path (doubleOrigin s) curr events next) : Path s curr events next := by
  induction run with
  | nil => exact .nil _
  | @segment curr mid out e es image one tail ih =>
    have segment : Replay (childImage image).bytes ((childImage image).addr s) curr e mid := by
      rw [child_address]
      cases image <;> exact one
    exact .segment (childImage image) segment ih

end Crypto.BlsG1Add.Standard.RISCV64
