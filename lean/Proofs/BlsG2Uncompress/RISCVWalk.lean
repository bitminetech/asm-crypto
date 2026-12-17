import Proofs.BlsG2Uncompress.RISCVInverseScope
import Proofs.BlsFpSqrt.RISCVStandardLinkedSail

set_option maxRecDepth 24000
set_option maxHeartbeats 540000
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


structure TextImage (bytes : List (Array UInt8)) (base : Addr) (s : CPU) : Prop where
  loaded : Crypto.Poly1305.RISCV64.loaded bytes base s
  executable : s.mem.canExec base (byteLength bytes + 2) = true

theorem TextImage.advance (h : TextImage bytes base s) (st : Stable s t) : TextImage bytes base t :=
  let image := st.keeps_executable_image h.loaded h.executable
  ⟨image.1, image.2⟩

theorem TextImage.widen (h : TextImage bytes base (view sc s)) : TextImage bytes base s := by
  have prot (i : Nat) (hi : i < byteLength bytes + 2) : sc.protected (base + BitVec.ofNat 64 i) :=
    (restricted_scope sc s.mem).exec _
      ((Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp h.executable i hi)
  refine ⟨fun i hi => ?_, ?_⟩
  · simpa only [view_mem, restricted_read8] using h.loaded i hi
  · exact (Crypto.BlsFp6Mul.RISCV64.restricted_exec prot).symm.trans h.executable

structure PolyCertificate (bytes : List (Array UInt8)) : Prop where
  valid : (bytes.all fun bytes => (Crypto.Poly1305.RISCV64.decodeChunk bytes).any validPoly) = true
  decode : ∀ (m : Machine) n, DecodeProfile m → n < bytes.length →
    ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk bytes m n


structure PolyImage (bytes : List (Array UInt8)) : Prop extends PolyCertificate bytes where
  packed : ∀ c ∈ bytes, ChunkPacked c

def PowerCode (base : Addr) (s : CPU) : Prop :=
  ∀ {sc : BorrowScope}, ScopedPermissions sc s.mem →
    Crypto.BlsFpPow.RISCV64.Standard.CodeHeld base sc.protected

inductive Walk : CPU → List (List Access) → CPU → Prop where
  | nil (s : CPU) : Walk s [] s
  | scalar {bytes base s events t} (image : TextImage bytes base s) (verified : CheckedSailImage bytes)
      (run : Crypto.P256.ModAdd.RISCV64.Linked.Replay bytes base s events t) : Walk s events t
  | poly {bytes base s ops events t} (image : TextImage bytes base s) (verified : PolyImage bytes)
      (run : Crypto.Poly1305.RISCV64.Replay bytes base s ops events t) : Walk s events t
  | power {base s events t} (code : PowerCode base s)
      (run : Crypto.BlsFpPow.RISCV64.Standard.Native base s events t) : Walk s events t
  | inverse {base s events t} (run : InversePath base s events t) : Walk s events t
  | append {s t u a b} (first : Walk s a t) (last : Walk t b u) : Walk s (a ++ b) u

theorem Walk.stable (run : Walk s events t) : Stable s t := by
  induction run with
  | nil => exact .refl _
  | scalar _ _ path => exact linked_stable path
  | poly _ _ path => exact poly_stable path
  | power _ path => exact power_stable path
  | inverse path => exact inverse_stable path.full
  | append _ _ first last => exact first.trans last

def OwnedEvents (sc : BorrowScope) (events : List (List Access)) : Prop :=
  ∀ e ∈ events, ∀ a ∈ e, CallAccess sc (memoryEvent a)

theorem Walk.borrowed (run : Walk s events t) (rights : ScopedPermissions sc s.mem) :
    OwnedEvents sc events := by
  induction run with
  | nil => intro e h; cases h
  | scalar _ _ path => exact path.borrowed_accesses rights
  | poly _ _ path => exact path.borrowed_accesses rights
  | power _ path => exact path.borrowed rights
  | inverse path =>
    cases path with
    | run c p => exact native_borrowed_enclosing (inverse_included c rights) rights p
  | append p _ first last =>
    intro e h
    exact (List.mem_append.mp h).elim (first rights e)
      (last (rights.preserved (congrFun p.stable.permissions)) e)

#print axioms TextImage.advance
#print axioms TextImage.widen
#print axioms Walk.stable
#print axioms Walk.borrowed

end Crypto.BlsG2Uncompress.RISCV64
