import Proofs.BlsFp2MulStandard.RISCVCode
import Proofs.BlsFpAdd.RISCVStandardEntryPath
import Proofs.BlsFpSub.RISCVStandardEntryPath
import Proofs.BlsFp2MulStandard.RISCVSail
import Proofs.BlsFpMul.RISCVStandardSail

namespace Crypto.BlsFp2MulStandard.RISCV64

open Crypto.BlsFp2MulStandard.Image (riscvInstructions riscvAddDelta riscvSubDelta riscvMulDelta)
open Crypto.RISCV64 (CPU Addr Reg Access Memory)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations runDecoded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay Loaded fragment_replay CheckedSailImage)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (allPerm_true_iff read8_of_cell)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (Region)

def stack (s : CPU) : Region := ⟨s.reg 2 - 304, 304⟩
def leftInput (s : CPU) : Region := ⟨s.reg 10, 96⟩
def rightInput (s : CPU) : Region := ⟨s.reg 11, 96⟩
def destination (s : CPU) : Region := ⟨s.reg 12, 96⟩
def constants (s : CPU) : Operation → Region
  | .add => ⟨s.pc + BitVec.ofInt 64 riscvAddDelta + BitVec.ofNat 64 Crypto.BlsFpAdd.StandardImage.riscvModulusOffset, 48⟩
  | .subtract => ⟨s.pc + BitVec.ofInt 64 riscvSubDelta + BitVec.ofNat 64 Crypto.BlsFpSub.StandardImage.riscvModulusOffset, 48⟩
  | .multiply => ⟨s.pc + BitVec.ofInt 64 riscvMulDelta + BitVec.ofNat 64 Crypto.BlsFpMul.Standard.riscvModulusOffset, 56⟩

inductive Image where
  | wrapper | subtract | addition | montgomery

def Image.bytes : Image → List (Array UInt8)
  | .wrapper => riscvInstructions
  | .subtract => Crypto.BlsFpSub.StandardImage.riscvInstructions
  | .addition => Crypto.BlsFpAdd.StandardImage.riscvInstructions
  | .montgomery => Crypto.BlsFpMul.Standard.riscvInstructions

def Image.addr (s : CPU) : Image → Addr
  | .wrapper => s.pc
  | .subtract => s.pc + BitVec.ofInt 64 riscvSubDelta
  | .addition => s.pc + BitVec.ofInt 64 riscvAddDelta
  | .montgomery => s.pc + BitVec.ofInt 64 riscvMulDelta

open LeanRV64D

private theorem aes_of_poly {width : Nat} {ast : instruction} {op : Crypto.Poly1305.RISCV64.Op}
    (project : polyInstruction (width, ast) = some op) :
    aesInstruction (width, ast) = some (.core op) := by
  unfold aesInstruction
  split
  next off r d eq =>
    change ast = _ at eq
    subst ast
    simp [polyInstruction, chachaInstruction, hmacInstruction, expanded, shaInstruction, scalar, scalarOp] at project
  next r d eq =>
    change ast = _ at eq
    subst ast
    simp [polyInstruction, chachaInstruction, hmacInstruction, expanded, shaInstruction, scalar, scalarOp] at project
  next imm r d eq =>
    change ast = _ at eq
    subst ast
    simp [polyInstruction, chachaInstruction, hmacInstruction, expanded, shaInstruction, scalar, scalarOp] at project
  next off r eq =>
    change ast = _ at eq
    subst ast
    simp [polyInstruction, chachaInstruction, hmacInstruction, expanded, shaInstruction, scalar, scalarOp] at project
  next =>
    rw [project]
    rfl


set_option maxRecDepth 32000 in
set_option maxHeartbeats 12000000 in
theorem mul_decoder :
    (Crypto.BlsFpMul.Standard.riscvInstructions.all fun c =>
      decide (Crypto.AES128CTR.RISCV64.decodeChunk c = (Crypto.Poly1305.RISCV64.decodeChunk c).map Op.core)) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem Image.verified (image : Image) : CheckedSailImage image.bytes := by
  cases image with
  | wrapper => exact wrapper_sail
  | subtract => exact Crypto.BlsFpSub.RISCV64.Standard.sail_image
  | addition => exact Crypto.BlsFpAdd.RISCV64.Standard.sail_image
  | montgomery =>
    refine ⟨by decide +kernel, ?_⟩
    intro machine profile idx within
    obtain ⟨width, ast, op, decoded, project, legacy⟩ :=
      Crypto.BlsFpMul.RISCV64.StandardCall.sail_certificate machine idx profile within
    have member : Crypto.BlsFpMul.Standard.riscvInstructions[idx]! ∈ Crypto.BlsFpMul.Standard.riscvInstructions := by
      rw [getElem!_pos Crypto.BlsFpMul.Standard.riscvInstructions idx within]
      exact List.getElem_mem within
    have same := List.all_eq_true.mp mul_decoder _ member
    simp only [decide_eq_true_eq] at same
    refine ⟨width, ast, .core op, decoded, aes_of_poly project, ?_⟩
    rw [show Image.montgomery.bytes = Crypto.BlsFpMul.Standard.riscvInstructions from rfl, same, legacy]
    rfl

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
  left : ReadWindow (leftInput s) curr.mem
  right : ReadWindow (rightInput s) curr.mem
  table : ∀ op : Operation, ReadWindow (constants s op) curr.mem
  result : WriteWindow (destination s) curr.mem
  stackRead : ReadWindow (stack s) curr.mem
  stackWrite : WriteWindow (stack s) curr.mem

private theorem keep_permissions {bytes : List (Array UInt8)} {addr : Addr} {s curr out : CPU}
    {events : List (List Access)} (segment : Replay bytes addr curr events out) (grants : Permissions s curr) :
    Permissions s out := by
  exact ⟨fun off aligned fits => keeps_grant segment _ (grants.left off aligned fits),
    fun off aligned fits => keeps_grant segment _ (grants.right off aligned fits),
    fun op off aligned fits => keeps_grant segment _ (grants.table op off aligned fits),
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

theorem Path.leaf {start curr next : CPU} (image : Image) {events : List (List Access)}
    (segment : Replay image.bytes (image.addr start) curr events next) :
    Path start curr events next := by
  rw [← List.append_nil events]
  exact Path.segment image segment (.nil _)

end Crypto.BlsFp2MulStandard.RISCV64
