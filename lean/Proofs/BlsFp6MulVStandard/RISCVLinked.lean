import Proofs.BlsFp6MulVStandard.RISCVPrepare
import Proofs.BlsFp2MulNrStandard.RISCVReplay
import Proofs.RISCV64.Generated.SailBlsFp6MulVStandardDecode

namespace Crypto.BlsFp6MulVStandard.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access Memory)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations runDecoded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay Loaded fragment_replay CheckedSailImage)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (allPerm_true_iff read8_of_cell)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.RISCV64.SailPort

set_option maxRecDepth 16000
attribute [local irreducible] child
open Crypto.Baseline (Region)

inductive Image where
  | wrapper
  | child (image : Crypto.BlsFp2MulNrStandard.RISCV64.ImageId)

def Image.bytes : Image → List (Array UInt8)
  | .wrapper => Crypto.BlsFp6MulVStandard.Image.riscvInstructions
  | .child image => image.bytes

def Image.addr (s : CPU) : Image → Addr
  | .wrapper => s.pc
  | .child image => image.addr (Crypto.BlsFp6MulVStandard.RISCV64.child s)

private theorem sail_wrapper : CheckedSailImage Crypto.BlsFp6MulVStandard.Image.riscvInstructions := by
  refine ⟨by decide +kernel, ?_⟩
  intro machine profile offset fits
  apply blsfp6mulvstandardDecodeAtStarts machine profile offset
  rw [← Option.some.inj blsfp6mulvstandardDecodeStartsComplete]
  exact List.mem_range.mpr fits

theorem Image.verified (image : Image) : CheckedSailImage image.bytes :=
  match image with
  | .wrapper => sail_wrapper
  | .child image => image.verified

structure Placed (s curr : CPU) : Prop where
  image : ∀ r : Image, Loaded r.bytes (r.addr s) curr.mem
  exec : ∀ r : Image, curr.mem.canExec (r.addr s) (byteLength r.bytes + 2) = true
  wrapperFetchSuffix : ∀ i, (fits : i < Crypto.BlsFp6MulVStandard.Image.riscvReturnFetchSuffix.size) →
    curr.mem.read8 (s.pc + BitVec.ofNat 64 (byteLength (Image.bytes .wrapper) + i)) =
      (Crypto.BlsFp6MulVStandard.Image.riscvReturnFetchSuffix[i]).toBitVec
  even : ∀ r : Image, (r.addr s).toNat % 2 = 0

private theorem Placed.grants {s curr : CPU} (places : Placed s curr) (r : Image) :
    CodeGrants r.bytes (r.addr s) curr := by
  refine ⟨places.even r, (allPerm_true_iff _ _ _ _).mpr ?_⟩
  intro i hi
  exact (allPerm_true_iff _ _ _ _).mp (places.exec r) i (by omega)

private theorem Placed.advance (s curr : CPU) (places : Placed s curr) (op : Op)
    (grants : (op.accesses curr).all (Access.permitted curr.mem) = true) : Placed s (op.step curr) := by
  refine ⟨?_, ?_, ?_, places.even⟩
  · intro r i hi
    have pinned := (allPerm_true_iff _ _ _ _).mp (places.exec r) i (by omega)
    change (curr.mem.perm (r.addr s + BitVec.ofNat 64 i)).x = true at pinned
    have untouched := op.protected_cell curr (r.addr s + BitVec.ofNat 64 i) grants (by simp [pinned])
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ untouched)).trans (places.image r i hi)
  · intro r
    simp only [Arm64.Memory.canExec, allPerm_eq_of_perm (op.permissions curr) (·.x)]
    exact places.exec r
  · intro i fit
    have bound : byteLength (Image.bytes .wrapper) + i < byteLength (Image.bytes .wrapper) + 2 := by
      have two : Crypto.BlsFp6MulVStandard.Image.riscvReturnFetchSuffix.size = 2 := rfl
      omega
    have pin := (allPerm_true_iff _ _ _ _).mp (places.exec .wrapper) _ bound
    change (curr.mem.perm (s.pc + BitVec.ofNat 64 (byteLength (Image.bytes .wrapper) + i))).x = true at pin
    have untouched := op.protected_cell curr (s.pc + BitVec.ofNat 64 (byteLength (Image.bytes .wrapper) + i)) grants (by simp [pin])
    exact (read8_of_cell _ untouched).trans (places.wrapperFetchSuffix i fit)

private theorem segment_keeps_placed {bytes : List (Array UInt8)} {addr : Addr} {s curr out : CPU}
    {events : List (List Access)} (segment : Replay bytes addr curr events out) (placed : Placed s curr) :
    Placed s out := by
  induction segment with
  | nil => exact placed
  | step _ allowed _ ih => exact ih (placed.advance _ _ _ allowed)

private theorem segment_keeps_grant {bytes : List (Array UInt8)} {addr : Addr} {curr out : CPU}
    {events : List (List Access)} (segment : Replay bytes addr curr events out)
    (a : Access) (granted : a.permitted curr.mem = true) : a.permitted out.mem = true := by
  induction segment with
  | nil => exact granted
  | step _ _ _ ih => exact ih (Op.permitted_after _ _ a granted)

open Crypto.Baseline (Region)

abbrev ReadWindow (r : Region) (mem : Memory) :=
  ∀ off, off % 8 = 0 → off + 8 ≤ r.bytes → (Access.read (r.base + BitVec.ofNat 64 off) .double).permitted mem = true

abbrev WriteWindow (r : Region) (mem : Memory) :=
  ∀ off, off % 8 = 0 → off + 8 ≤ r.bytes → (Access.write (r.base + BitVec.ofNat 64 off) .double).permitted mem = true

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

theorem Path.keeps_grant {s curr out : CPU} {events : List (List Access)} (run : Path s curr events out)
    (a : Access) (grant : a.permitted curr.mem = true) : a.permitted out.mem = true := by
  induction run with
  | nil => exact grant
  | segment _ one _ ih => exact ih (segment_keeps_grant one _ grant)

theorem lift_child {s curr out : CPU} {events : List (List Access)}
    (run : Crypto.BlsFp2MulNrStandard.RISCV64.Path (child s) curr events out) : Path s curr events out := by
  induction run with
  | nil => exact .nil _
  | segment image one _ ih => exact .segment (.child image) one ih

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

end Crypto.BlsFp6MulVStandard.RISCV64
