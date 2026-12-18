import Proofs.BlsMillerDouble.RISCVSites
import Proofs.BlsMillerAdd.RISCVSites
import Proofs.BlsG2Add.RISCVLinked
import Proofs.BlsFp2MulFpStandard.RISCVReplay
import Proofs.BlsFp2NegStandard.RISCVReplay

set_option autoImplicit false
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
namespace Crypto.BlsMiller.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access Memory)
open Crypto.AES128CTR.RISCV64 (DataGrants observations runDecoded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay Loaded fragment_replay CheckedSailImage)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (allPerm_true_iff read8_of_cell)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.Baseline (Region)


def delta (k : Bool) (op : BlsMiller.Op) :=
  if k then BlsMillerAdd.RISCV64.delta op else BlsMillerDouble.RISCV64.delta op

def anchor (k : Bool) (s : CPU) (op : BlsMiller.Op) : CPU :=
  {s with pc := s.pc + BitVec.ofInt 64 (delta k op)}

def sumAnchor (s : CPU) : CPU :=
  {s with pc := s.pc + BitVec.ofInt 64 BlsMillerAdd.Image.riscvG2AddDelta}

def wrapper (k : Bool) :=
  if k then BlsMillerAdd.Image.riscvInstructions else BlsMillerDouble.Image.riscvInstructions

/-- Direct Fp2 addition only occurs in doubling. The G2 subtree is
    attached only to the chord wrapper. -/
inductive Image (k : Bool) where
  | wrapperCode
  | multiply (which : BlsFp2MulStandard.RISCV64.Image)
  | addition (dbl : k = false) (which : BlsFp2AddStandard.RISCV64.ImageId)
  | subtract (which : BlsFp2SubStandard.RISCV64.ImageId)
  | square (which : BlsFp2SquareStandard.RISCV64.Image)
  | scale (which : BlsFp2MulFpStandard.RISCV64.ImageId)
  | neg (which : BlsFp2NegStandard.RISCV64.Image)
  | sum (add : k = true) (which : BlsG2Add.RISCV64.Image)

def Image.bytes {k : Bool} : Image k → List (Array UInt8)
  | .wrapperCode => wrapper k
  | .multiply i => i.bytes
  | .addition _ i => i.bytes
  | .subtract i => i.bytes
  | .square i => i.bytes
  | .scale i => i.bytes
  | .neg i => i.bytes
  | .sum _ i => i.bytes

def Image.addr {k : Bool} (s : CPU) : Image k → Addr
  | .wrapperCode => s.pc
  | .multiply i => i.addr (anchor k s .mul)
  | .addition _ i => i.addr (anchor k s .add)
  | .subtract i => i.addr (anchor k s .sub)
  | .square i => i.addr (anchor k s .square)
  | .scale i => i.addr (anchor k s .scaleX)
  | .neg i => i.addr (anchor k s .neg)
  | .sum _ i => i.addr (sumAnchor s)

theorem Image.verified {k : Bool} (image : Image k) : CheckedSailImage image.bytes := by
  cases image with
  | wrapperCode =>
    cases k
    · exact BlsMillerDouble.RISCV64.wrapper_sail_image
    · exact BlsMillerAdd.RISCV64.wrapper_sail_image
  | multiply i => exact i.verified
  | addition _ i => exact i.verified
  | subtract i => exact i.verified
  | square i => exact i.verified
  | scale i => exact i.verified
  | neg i => exact i.verified
  | sum _ i => exact i.verified

open Crypto.AES128CTR.RISCV64 (Op)

structure Placed (k : Bool) (s curr : CPU) : Prop where
  image : ∀ r : Image k, Loaded r.bytes (r.addr s) curr.mem
  exec : ∀ r : Image k, curr.mem.canExec (r.addr s) (byteLength r.bytes + 2) = true
  even : ∀ r : Image k, (r.addr s).toNat % 2 = 0

variable {k : Bool}

theorem Placed.grants {s curr : CPU} (places : Placed k s curr) (r : Image k) :
    CodeGrants r.bytes (r.addr s) curr := by
  refine ⟨places.even r, (allPerm_true_iff _ _ _ _).mpr ?_⟩
  intro i hi
  exact (allPerm_true_iff _ _ _ _).mp (places.exec r) i (by omega)

private theorem Placed.advance (s curr : CPU) (places : Placed k s curr) (op : Crypto.AES128CTR.RISCV64.Op)
    (grants : (op.accesses curr).all (Access.permitted curr.mem) = true) : Placed k s (op.step curr) := by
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
    {events : List (List Access)} (segment : Replay bytes addr curr events out) (placed : Placed k s curr) :
    Placed k s out := by
  induction segment with
  | nil => exact placed
  | step _ allowed _ ih => exact ih (placed.advance _ _ _ allowed)

private theorem keeps_grant {bytes : List (Array UInt8)} {addr : Addr} {curr out : CPU}
    {events : List (List Access)} (segment : Replay bytes addr curr events out)
    (a : Access) (granted : a.permitted curr.mem = true) : a.permitted out.mem = true := by
  induction segment with
  | nil => exact granted
  | step _ _ _ ih => exact ih (Crypto.AES128CTR.RISCV64.Op.permitted_after _ _ a granted)

abbrev ReadWindow (r : Region) (mem : Memory) :=
  ∀ off, off % 8 = 0 → off + 8 ≤ r.bytes → (Access.read (r.base + BitVec.ofNat 64 off) .double).permitted mem = true

abbrev WriteWindow (r : Region) (mem : Memory) :=
  ∀ off, off % 8 = 0 → off + 8 ≤ r.bytes → (Access.write (r.base + BitVec.ofNat 64 off) .double).permitted mem = true

inductive Path (k : Bool) (s : CPU) : CPU → List (List Access) → CPU → Prop where
  | nil (curr : CPU) : Path k s curr [] curr
  | segment {curr next out : CPU} {e es : List (List Access)}
      (image : Image k) (segment : Replay image.bytes (image.addr s) curr e next)
      (tail : Path k s next es out) : Path k s curr (e ++ es) out

theorem Path.keeps_placed {s curr out : CPU} {events : List (List Access)} (run : Path k s curr events out)
    (placed : Placed k s curr) : Placed k s out := by
  induction run with
  | nil => exact placed
  | segment _ one _ ih => exact ih (segment_keeps_placed one placed)

theorem Path.append {s curr mid out : CPU} {first last : List (List Access)}
    (front : Path k s curr first mid) (back : Path k s mid last out) : Path k s curr (first ++ last) out := by
  induction front with
  | nil => exact back
  | segment image one _ ih => simpa only [List.append_assoc] using Path.segment image one (ih back)

theorem Path.permission {s curr out : CPU} {events : List (List Access)} (run : Path k s curr events out)
    (a : Access) (h : a.permitted curr.mem = true) : a.permitted out.mem = true := by
  induction run with
  | nil => exact h
  | segment _ front _ ih => exact ih (keeps_grant front a h)

theorem Path.one {start curr : CPU} (places : Placed k start curr) (image : Image k)
    {off : Nat} {ops : List Crypto.AES128CTR.RISCV64.Op} (checked : Crypto.P256.ModAdd.RISCV64.Linked.checkFragment image.bytes off ops = true)
    (pc : curr.pc = image.addr start + BitVec.ofNat 64 off) (data : DataGrants ops curr) :
    Path k start curr (observations ops curr) (runDecoded ops curr) := by
  rw [← List.append_nil (observations ops curr)]
  exact Path.segment image
    (fragment_replay checked pc (places.image image) (places.grants image) data) (.nil _)

theorem Path.leaf {start curr next : CPU} (image : Image k) {events : List (List Access)}
    (segment : Replay image.bytes (image.addr start) curr events next) :
    Path k start curr events next := by
  rw [← List.append_nil events]
  exact Path.segment image segment (.nil _)

#print axioms Image.verified
#print axioms Placed.grants
#print axioms Path.keeps_placed
#print axioms Path.append
#print axioms Path.permission
#print axioms Path.one
#print axioms Path.leaf

end Crypto.BlsMiller.RISCV64
