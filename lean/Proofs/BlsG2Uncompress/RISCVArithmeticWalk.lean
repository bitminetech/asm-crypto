import Proofs.BlsG2Uncompress.RISCVWalk
import Proofs.BlsG2Uncompress.RISCVNegFrame
import Proofs.BlsG2Uncompress.RISCVCode

set_option maxRecDepth 24000
set_option maxHeartbeats 840000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsG2Uncompress.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants)
open Crypto.BlsFpNeg (FieldElement)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp2Add (Element)
open Crypto.BlsG2Uncompress.ARM64 (readMemoryBytes)

variable {base : Addr} {s t a b u v : CPU} {high : Bool} {events : List (List Access)}


open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.RISCV64 (BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Keccak256 (byteLength)
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun CheckedSailImage)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem view_pc restricted_read8 restricted_scope restore_replay)
open Crypto.BlsFpSqrt.RISCV64.Standard (restore_poly restore_power)
open Crypto.BlsFpInverse.RISCV64.Standard (restore_enclosing EnclosingSail native_borrowed_enclosing widen_placement)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions within_scope)
open Crypto.ARM64.Imported (canExec_cells_eq read8_of_cell)

variable {sc : BorrowScope} {bytes : List (Array UInt8)}


theorem Replay.walk (path : Replay base s events t) (image : TextImage riscvInstructions base s) :
    Walk s events t := by
  apply Walk.scalar image wrapper_sail
  induction path with
  | nil => exact .nil _
  | step fetched grants _ ih =>
    exact .step fetched grants (ih (image.advance (Replay.stable (.step fetched grants (.nil _)))))


theorem square_path_walk (path : Crypto.BlsFp2SquareStandard.RISCV64.Path u a events b)
    (images : ∀ i : Crypto.BlsFp2SquareStandard.RISCV64.Image, TextImage i.bytes (i.addr u) a) : Walk a events b := by
  induction path with
  | nil => exact .nil _
  | segment i head _ ih =>
    exact .append (.scalar (images i) i.verified head)
      (ih (fun j => (images j).advance (linked_stable head)))

theorem square_image (room : SquarePlacement (squareEntry base s)) (st : Stable s a)
    (i : Crypto.BlsFp2SquareStandard.RISCV64.Image) :
    TextImage i.bytes (i.addr (squareEntry base a)) (squareEntry base a) := by
  have left := entered_effect .square base a
  have right := entered_effect .square base s
  have pc : (squareEntry base a).pc = (squareEntry base s).pc := left.pc.trans right.pc.symm
  have pos : i.addr (squareEntry base a) = i.addr (squareEntry base s) := by
    cases i <;> simp only [Crypto.BlsFp2SquareStandard.RISCV64.Image.addr, pc]
  rw [pos]
  exact TextImage.advance ⟨room.placed.image i, room.placed.exec i⟩ (st.memory right.memory left.memory)

theorem cube_path_walk (path : Crypto.BlsFp2MulStandard.RISCV64.Path u a events b)
    (images : ∀ i : Crypto.BlsFp2MulStandard.RISCV64.Image, TextImage i.bytes (i.addr u) a) : Walk a events b := by
  induction path with
  | nil => exact .nil _
  | segment i head _ ih =>
    exact .append (.scalar (images i) i.verified head)
      (ih (fun j => (images j).advance (linked_stable head)))

theorem cube_image (room : MulPlacement (cubeEntry base s)) (st : Stable s a)
    (i : Crypto.BlsFp2MulStandard.RISCV64.Image) :
    TextImage i.bytes (i.addr (cubeEntry base a)) (cubeEntry base a) := by
  have left := entered_effect .cube base a
  have right := entered_effect .cube base s
  have pc : (cubeEntry base a).pc = (cubeEntry base s).pc := left.pc.trans right.pc.symm
  have pos : i.addr (cubeEntry base a) = i.addr (cubeEntry base s) := by
    cases i <;> simp only [Crypto.BlsFp2MulStandard.RISCV64.Image.addr, pc]
  rw [pos]
  exact TextImage.advance ⟨room.placed.image i, room.placed.exec i⟩ (st.memory right.memory left.memory)

theorem add_path_walk (path : Crypto.BlsFp2AddStandard.RISCV64.Path u a events b)
    (images : ∀ i : Crypto.BlsFp2AddStandard.RISCV64.ImageId, TextImage i.bytes (i.addr u) a) : Walk a events b := by
  induction path with
  | nil => exact .nil _
  | segment i head _ ih =>
    exact .append (.scalar (images i) i.verified head)
      (ih (fun j => (images j).advance (linked_stable head)))

theorem add_image (room : AddPlacement (addLayout base s)) (st : Stable s a)
    (i : Crypto.BlsFp2AddStandard.RISCV64.ImageId) :
    TextImage i.bytes (i.addr (addEntry base a)) (addEntry base a) := by
  have left := entered_effect .add base a
  have right := entered_effect .add base {s with pc := base + 0x164#64}
  have pc : (addEntry base a).pc = (addLayout base s).pc := left.pc.trans right.pc.symm
  have pos : i.addr (addEntry base a) = i.addr (addLayout base s) := by
    cases i <;> simp only [Crypto.BlsFp2AddStandard.RISCV64.ImageId.addr, pc]
  rw [pos]
  exact TextImage.advance ⟨room.placed.image i, room.placed.exec i⟩ (st.memory right.memory left.memory)

theorem neg_path_walk (path : Crypto.BlsFp2NegStandard.RISCV64.Path u a events b)
    (images : ∀ i : Crypto.BlsFp2NegStandard.RISCV64.Image, TextImage i.bytes (i.addr u) a) : Walk a events b := by
  induction path with
  | nil => exact .nil _
  | segment i head _ ih =>
    exact .append (.scalar (images i) i.verified head)
      (ih (fun j => (images j).advance (linked_stable head)))

theorem neg_image (room : NegPlacement (negEntry base s)) (st : Stable s a)
    (i : Crypto.BlsFp2NegStandard.RISCV64.Image) :
    TextImage i.bytes (i.addr (negEntry base a)) (negEntry base a) := by
  have left := entered_effect .negate base a
  have right := entered_effect .negate base s
  have pc : (negEntry base a).pc = (negEntry base s).pc := left.pc.trans right.pc.symm
  have pos : i.addr (negEntry base a) = i.addr (negEntry base s) := by
    cases i <;> simp only [Crypto.BlsFp2NegStandard.RISCV64.Image.addr, Crypto.BlsFp2NegStandard.RISCV64.calleeAddr, pc]
  rw [pos]
  exact TextImage.advance ⟨room.placed.image i, room.placed.exec i⟩ (st.memory right.memory left.memory)

#print axioms Replay.walk
#print axioms square_path_walk
#print axioms square_image
#print axioms cube_path_walk
#print axioms cube_image
#print axioms add_path_walk
#print axioms add_image
#print axioms neg_path_walk
#print axioms neg_image

end Crypto.BlsG2Uncompress.RISCV64
