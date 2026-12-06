import Proofs.BlsG2Add.RISCVDecode
import Proofs.BlsG2Double.RISCVLinked
import Proofs.BlsFp2Mul.RISCVSchedule
import Proofs.BlsFp2Add.RISCVReplay
import Proofs.BlsFp2Sub.RISCVReplay
import Proofs.BlsFp2Square.RISCVLinked
import Proofs.BlsG2Add.MemoryPlan

namespace Crypto.BlsG2Add.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access Memory)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations runDecoded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay Loaded fragment_replay CheckedSailImage)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (allPerm_true_iff read8_of_cell)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.Baseline (Region)
open Crypto.BlsG2Double (Callee)

def layout (s : CPU) : Layout :=
  ⟨s.reg 10,s.reg 11,s.reg 12,s.reg 2-1168#64,⟨s.reg 2-1552#64,384⟩⟩

def stack (s : CPU) : Region := ⟨s.reg 2-2624#64,2624⟩

def doubleAnchor (s : CPU) : CPU := {s with pc := s.pc+BitVec.ofInt 64 riscvDoubleDelta}

def anchor (s : CPU) (c : Callee) : CPU := {s with pc := s.pc+BitVec.ofInt 64 (delta c)}

def constants (s : CPU) : Region := BlsG2Double.RISCV64.constants (doubleAnchor s)

theorem child_location (s : CPU) (c : Callee) : (BlsG2Double.RISCV64.anchor (doubleAnchor s) c).pc = (anchor s c).pc := by
  change s.pc+BitVec.ofInt 64 riscvDoubleDelta+BitVec.ofInt 64 (BlsG2Double.RISCV64.Callee.delta c) =
    s.pc+BitVec.ofInt 64 (delta c)
  rw [BitVec.add_assoc]
  congr 1
  cases c <;> decide +kernel

inductive Image where
  | wrapper
  | child (routine : BlsG2Double.RISCV64.Image)

def Image.bytes : Image → List (Array UInt8)
  | .wrapper => riscvInstructions
  | .child image => image.bytes

def Image.addr (s : CPU) : Image → Addr
  | .wrapper => s.pc
  | .child image => image.addr (doubleAnchor s)

theorem Image.verified (image : Image) : CheckedSailImage image.bytes := by
  cases image with
  | wrapper => exact wrapper_sail
  | child image => exact image.verified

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
theorem lift_child {s before after : CPU} {events : List (List Access)}
    (path : BlsG2Double.RISCV64.Path (doubleAnchor s) before events after) : Path s before events after := by
  induction path with
  | nil s => exact .nil s
  | segment image one _ ih => exact .segment (.child image) one ih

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

end Crypto.BlsG2Add.RISCV64
