import Proofs.BlsFp12MulLine.RISCVFragments
import Proofs.BlsFp6Add.RISCVReplay
import Proofs.BlsFp6Sub.RISCVReplay
import Proofs.BlsFp6MulV.RISCVLinked
import Proofs.BlsFp2Mul.RISCVSchedule
import Proofs.BlsFp2Add.RISCVReplay
import Proofs.BlsFp2Sub.RISCVReplay
import Proofs.BlsFp2MulNr.RISCVLinked
import Proofs.BlsFp12MulLine.Memory

namespace Crypto.BlsFp12MulLine.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access Memory)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations runDecoded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay Loaded fragment_replay CheckedSailImage)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (allPerm_true_iff read8_of_cell)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.Baseline (Region)

def layout (s : CPU) : Layout :=
  ⟨s.reg 10, s.reg 11, s.reg 2 - 1456#64, ⟨s.reg 2 - 1840#64, 384⟩⟩

def stack (s : CPU) : Region := ⟨s.reg 2 - 1840#64, 1840⟩
def constants (s : CPU) : Region := ⟨s.pc + BitVec.ofInt 64 riscvMul2Delta + 34520#64, 56⟩

def anchor (s : CPU) (c : Callee) : CPU := { s with pc := s.pc + BitVec.ofInt 64 c.rvDelta }

inductive Image where
  | wrapper
  | multiply (which : BlsFp2Mul.RISCV64.Image)
  | addition (which : BlsFp2Add.RISCV64.Image)
  | subtract (which : BlsFp2Sub.RISCV64.Image)
  | nonresidue (which : BlsFp2MulNr.RISCV64.Image)
  | addition6 (which : BlsFp6Add.RISCV64.Image)
  | subtract6 (which : BlsFp6Sub.RISCV64.Image)
  | rotation6 (which : BlsFp6MulV.RISCV64.Image)

def Image.bytes : Image → List (Array UInt8)
  | .wrapper => riscvInstructions
  | .multiply image => image.bytes
  | .addition image => image.bytes
  | .subtract image => image.bytes
  | .nonresidue image => image.bytes
  | .addition6 image => image.bytes
  | .subtract6 image => image.bytes
  | .rotation6 image => image.bytes

def Image.addr (s : CPU) : Image → Addr
  | .wrapper => s.pc
  | .multiply image => image.addr (anchor s .multiply2)
  | .addition image => image.addr (anchor s .add2)
  | .subtract image => image.addr (anchor s .subtract2)
  | .nonresidue image => image.addr (anchor s .twist2)
  | .addition6 image => image.addr (anchor s .add6)
  | .subtract6 image => image.addr (anchor s .subtract6)
  | .rotation6 .wrapper => (anchor s .rotate6).pc
  | .rotation6 (.child image) => image.addr { (anchor s .rotate6) with
      pc := BlsFp6MulV.RISCV64.calleeAddr (anchor s .rotate6) }

theorem Image.verified (image : Image) : CheckedSailImage image.bytes := by
  cases image with
  | wrapper => exact wrapper_sail
  | multiply image => exact image.verified
  | addition image => exact image.verified
  | subtract image => exact image.verified
  | nonresidue image => exact image.verified
  | addition6 image => exact image.verified
  | subtract6 image => exact image.verified
  | rotation6 image => exact image.verified

structure Placed (s curr : CPU) : Prop where
  image : ∀ r : Image, Loaded r.bytes (r.addr s) curr.mem
  exec : ∀ r : Image, curr.mem.canExec (r.addr s) (byteLength r.bytes + 2) = true
  even : ∀ r : Image, (r.addr s).toNat % 2 = 0

theorem Placed.grants {s curr : CPU} (places : Placed s curr) (r : Image) :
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

theorem Path.append {s curr mid out : CPU} {first last : List (List Access)}
    (front : Path s curr first mid) (back : Path s mid last out) : Path s curr (first ++ last) out := by
  induction front with
  | nil => exact back
  | segment image one _ ih => simpa only [List.append_assoc] using Path.segment image one (ih back)

theorem Path.permission {s curr out : CPU} {events : List (List Access)} (run : Path s curr events out)
    (a : Access) (h : a.permitted curr.mem = true) : a.permitted out.mem = true := by
  induction run with
  | nil => exact h
  | segment _ front _ ih => exact ih (keeps_grant front a h)

set_option maxRecDepth 12000 in
theorem lift_multiply {s child curr out : CPU} {events : List (List Access)}
    (located : child.pc = (anchor s .multiply2).pc)
    (path : BlsFp2Mul.RISCV64.Path child curr events out) : Path s curr events out := by
  induction path with
  | nil => exact .nil _
  | segment image one _ ih =>
    apply Path.segment (Image.multiply image) _ ih
    cases image <;>
      simpa only [Image.addr, BlsFp2Mul.RISCV64.Image.addr, located] using one

set_option maxRecDepth 12000 in
theorem lift_addition {s child curr out : CPU} {events : List (List Access)}
    (located : child.pc = (anchor s .add2).pc)
    (path : BlsFp2Add.RISCV64.Path child curr events out) : Path s curr events out := by
  induction path with
  | nil => exact .nil _
  | segment image one _ ih =>
    apply Path.segment (Image.addition image) _ ih
    cases image
    · change Replay BlsFp2Add.riscvInstructions child.pc _ _ _ at one
      rw [located] at one
      exact one
    · change Replay BlsFpAdd.riscvInstructions (child.pc + _) _ _ _ at one
      rw [located] at one
      exact one

set_option maxRecDepth 12000 in
theorem lift_subtract {s child curr out : CPU} {events : List (List Access)}
    (located : child.pc = (anchor s .subtract2).pc)
    (path : BlsFp2Sub.RISCV64.Path child curr events out) : Path s curr events out := by
  induction path with
  | nil => exact .nil _
  | segment image one _ ih =>
    apply Path.segment (Image.subtract image) _ ih
    cases image
    · change Replay BlsFp2Sub.riscvInstructions child.pc _ _ _ at one
      rw [located] at one
      exact one
    · change Replay BlsFpSub.riscvInstructions (child.pc + _) _ _ _ at one
      rw [located] at one
      exact one

set_option maxRecDepth 12000 in
theorem lift_nonresidue {s child curr out : CPU} {events : List (List Access)}
    (located : child.pc = (anchor s .twist2).pc)
    (path : BlsFp2MulNr.RISCV64.Path child curr events out) : Path s curr events out := by
  induction path with
  | nil => exact .nil _
  | segment image one _ ih =>
    apply Path.segment (Image.nonresidue image) _ ih
    cases image <;>
      simpa only [Image.addr, BlsFp2MulNr.RISCV64.Image.addr, located] using one

theorem lift_addition6 {start child curr out : CPU} {events : List (List Access)}
    (addresses : ∀ i : BlsFp6Add.RISCV64.Image, i.addr child = (Image.addition6 i).addr start)
    (native : BlsFp6Add.RISCV64.Path child curr events out) : Path start curr events out := by
  induction native with
  | nil => exact .nil _
  | segment i one _ ih => exact .segment (.addition6 i) (addresses i ▸ one) ih

theorem lift_subtract6 {start child curr out : CPU} {events : List (List Access)}
    (addresses : ∀ i : BlsFp6Sub.RISCV64.Image, i.addr child = (Image.subtract6 i).addr start)
    (native : BlsFp6Sub.RISCV64.Path child curr events out) : Path start curr events out := by
  induction native with
  | nil => exact .nil _
  | segment i one _ ih => exact .segment (.subtract6 i) (addresses i ▸ one) ih

theorem lift_rotate6 {start child curr out : CPU} {events : List (List Access)}
    (addresses : ∀ i : BlsFp6MulV.RISCV64.Image, i.addr child = (Image.rotation6 i).addr start)
    (native : BlsFp6MulV.RISCV64.Path child curr events out) : Path start curr events out := by
  induction native with
  | nil => exact .nil _
  | segment i one _ ih => exact .segment (.rotation6 i) (addresses i ▸ one) ih

end Crypto.BlsFp12MulLine.RISCV64
