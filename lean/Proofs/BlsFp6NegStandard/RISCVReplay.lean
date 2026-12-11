import Proofs.BlsFp6NegStandard.RISCVCallLayout
import Proofs.BlsFp2NegStandard.RISCVReplay
import Proofs.RISCV64.Generated.SailBlsFp6NegStandardDecode

namespace Crypto.BlsFp6NegStandard.RISCV64

open Crypto.X25519.Add (Word)
open Crypto.RISCV64 (CPU Addr Reg Access Memory)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations runDecoded run_append)
open Crypto.Poly1305.RISCV64 (CodeGrants callerLeave)
open Crypto.P256.ModAdd.RISCV64 (SizedWindows sized_phase_grants)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay Loaded fragment_replay CheckedSailImage)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (allPerm_true_iff read8_of_cell)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)

open Crypto.RISCV64.SailPort

inductive Image where
  | caller
  | quadratic
  | fpNeg

def Image.bytes : Image → List (Array UInt8)
  | .caller => riscvInstructions
  | .quadratic => Crypto.BlsFp2NegStandard.riscvInstructions
  | .fpNeg => Crypto.BlsFpNeg.StandardImage.riscvInstructions

def Image.addr (s : CPU) : Image → Addr
  | .caller => s.pc
  | .quadratic => calleeAddr s
  | .fpNeg => calleeAddr s + BitVec.ofInt 64 Crypto.BlsFp2NegStandard.riscvReferenceDelta

set_option maxRecDepth 11000 in
private theorem wrapper_sail : CheckedSailImage riscvInstructions := by
  refine ⟨by decide +kernel, ?_⟩
  intro machine profile offset fits
  apply blsfp6negstandardDecodeAtStarts machine profile offset
  rw [← Option.some.inj blsfp6negstandardDecodeStartsComplete]
  exact List.mem_range.mpr fits

theorem Image.verified (image : Image) : CheckedSailImage image.bytes := by
  cases image
  · exact wrapper_sail
  · exact Crypto.BlsFp2NegStandard.RISCV64.Image.verified .caller
  · exact Crypto.BlsFp2NegStandard.RISCV64.Image.verified .fpNeg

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

private theorem keeps_grant {bytes : List (Array UInt8)} {addr : Addr} {curr out : CPU}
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

structure Permissions (s curr : CPU) : Prop where
  left : ReadWindow (left s) curr.mem
  table : ReadWindow (constants s) curr.mem
  result : WriteWindow (destination s) curr.mem
  stackRead : ReadWindow (stack s) curr.mem
  stackWrite : WriteWindow (stack s) curr.mem

private theorem keep_permissions {bytes : List (Array UInt8)} {addr : Addr} {s curr out : CPU}
    {events : List (List Access)} (segment : Replay bytes addr curr events out) (grants : Permissions s curr) :
    Permissions s out := by
  exact ⟨fun off aligned fits => keeps_grant segment _ (grants.left off aligned fits),
    fun off aligned fits => keeps_grant segment _ (grants.table off aligned fits),
    fun off aligned fits => keeps_grant segment _ (grants.result off aligned fits),
    fun off aligned fits => keeps_grant segment _ (grants.stackRead off aligned fits),
    fun off aligned fits => keeps_grant segment _ (grants.stackWrite off aligned fits)⟩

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

theorem Path.keeps_permissions {s curr out : CPU} {events : List (List Access)} (run : Path s curr events out)
    (grants : Permissions s curr) : Permissions s out := by
  induction run with
  | nil => exact grants
  | segment _ one _ ih => exact ih (keep_permissions one grants)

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

private def childImage : Crypto.BlsFp2NegStandard.RISCV64.Image → Image
  | .caller => .quadratic
  | .fpNeg => .fpNeg

private theorem child_bytes (image : Crypto.BlsFp2NegStandard.RISCV64.Image) :
    (childImage image).bytes = image.bytes := by cases image <;> rfl

private theorem child_base (start child : CPU) (same : child.pc = calleeAddr start)
    (image : Crypto.BlsFp2NegStandard.RISCV64.Image) :
    (childImage image).addr start = image.addr child := by
  cases image <;> simp [childImage, Image.addr, Crypto.BlsFp2NegStandard.RISCV64.Image.addr,
    Crypto.BlsFp2NegStandard.RISCV64.calleeAddr, same]

theorem Placed.for_child {start child curr : CPU} (placement : Placed start curr) (whereAt : child.pc = calleeAddr start) :
    Crypto.BlsFp2NegStandard.RISCV64.Placed child curr := by
  refine ⟨?_, ?_, ?_⟩
  · intro image
    simpa only [child_bytes, child_base start child whereAt image] using placement.image (childImage image)
  · intro image
    simpa only [child_bytes, child_base start child whereAt image] using placement.exec (childImage image)
  · intro image
    simpa only [child_base start child whereAt image] using placement.even (childImage image)

theorem Path.child {start child curr out : CPU} {events : List (List Access)}
    (whereAt : child.pc = calleeAddr start)
    (nested : Crypto.BlsFp2NegStandard.RISCV64.Path child curr events out) : Path start curr events out := by
  induction nested with
  | nil => exact .nil _
  | segment image next _ ih =>
    exact .segment (childImage image)
      (by simpa only [child_bytes, child_base start child whereAt image] using next) ih

end Crypto.BlsFp6NegStandard.RISCV64
