import Proofs.Ed25519PublicKey.RISCV64BorrowedSail
import Proofs.SHA512Block.RISCV64BorrowedPoly
import Proofs.Poly1305.RISCV64TraceFlow

namespace Crypto.Ed25519.PublicKey.RISCV64

open LeanRV64D (instruction)
open Crypto.RISCV64 (Addr CPU Access memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.ARM64.Imported (address_reconstruct allPerm_true_iff)
open Crypto.Keccak256 (DecodedBytes byteLength)
open Crypto.SHA512Block.RISCV64 (SegmentAccess)
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions within_scope permitted_access_borrow)

private def liftPoly (op : Op) : NativeOp := .core (.core (.core op))

private theorem polyProjection (decoded : Nat × instruction) (op : Op)
    (project : polyInstruction decoded = some op) : nativeInstruction decoded = some (liftPoly op) := by
  unfold nativeInstruction
  split
  next impossible =>
    obtain ⟨width, ast⟩ := decoded
    dsimp only at impossible
    subst ast
    simp [polyInstruction, chachaInstruction, hmacInstruction, shaInstruction,
      scalarOp, Crypto.RISCV64.SailPort.scalar, Crypto.RISCV64.SailPort.expanded] at project
  next => simp [Crypto.X25519.Invert.RISCV64.instruction, project, liftPoly]

theorem BorrowedSailTrace.append {P : Addr → Prop} {s t out a b}
    (front : BorrowedSailTrace P s a t) (back : BorrowedSailTrace P t b out) :
    BorrowedSailTrace P s (a ++ b) out := by
  induction front with
  | nil => exact back
  | step proof rest ih => exact .step proof (ih back)

def BorrowedPhase (P : Addr → Prop) (s out : CPU) : Prop :=
  ∃ events, BorrowedSailTrace P s events out

theorem BorrowedPhase.trans {P : Addr → Prop} {s t out : CPU}
    (front : BorrowedPhase P s t) (back : BorrowedPhase P t out) : BorrowedPhase P s out := by
  obtain ⟨a, h⟩ := front
  obtain ⟨b, k⟩ := back
  exact ⟨a ++ b, h.append k⟩

theorem BorrowedSailTrace.permissions {P : Addr → Prop} {s out events}
    (path : BorrowedSailTrace P s events out) (p : Addr) :
    out.mem.perm p = s.mem.perm p := by
  induction path with
  | nil => rfl
  | step proof tail ih => exact ih.trans (NativeOp.permissions _ _ p)

theorem BorrowedSailTrace.accesses {scope : BorrowScope} {s out events}
    (path : BorrowedSailTrace scope.protected s events out)
    (rights : ScopedPermissions scope s.mem) :
    ∀ e ∈ events, ∀ a ∈ e, CallAccess scope (memoryEvent a) := by
  induction path with
  | nil => simp
  | @step before out op tailEvents placed tail ih =>
    intro e found a access
    rcases List.mem_cons.mp found with rfl | later
    · exact permitted_access_borrow rights a (List.all_eq_true.mp placed.permitted.permitted a access)
    · exact ih (rights.preserved (NativeOp.permissions op before)) e later a access

theorem BorrowedPhase.permissions {P : Addr → Prop} {s out}
    (phase : BorrowedPhase P s out) (p : Addr) : out.mem.perm p = s.mem.perm p := by
  obtain ⟨_, path⟩ := phase
  exact path.permissions p

theorem BorrowedSailTrace.fromPoly {P : Addr → Prop} {s out events}
    (trace : Crypto.SHA512Block.RISCV64.BorrowedPolyTrace P s events out) :
    BorrowedSailTrace P s events out := by
  induction trace with
  | nil => exact .nil _
  | @step s out op events ready rest ih =>
    have instruction : BorrowedInstruction P s (liftPoly op) :=
      ⟨ready.code, ready.fetch, fun m profile => by
        obtain ⟨ast, first, projected⟩ := ready.decoded m profile
        exact ⟨ast, first, polyProjection _ _ projected⟩,
        ready.permitted, ready.within, ready.valid⟩
    exact .step instruction ih

theorem BorrowedSailTrace.fromPolyReplay {bytes : List (Array UInt8)} {base : Addr} {s out : CPU}
    {code : List Op} {events : List (List Access)} {scope : BorrowScope}
    (path : Replay bytes base s code events out) (loaded : loaded bytes base s)
    (entry : CodeGrants bytes base s) (placed : ChunkCodePlacement bytes base s.mem)
    (held : ∀ j < byteLength bytes + 2, scope.protected (base + BitVec.ofNat 64 j))
    (rights : ScopedPermissions scope s.mem)
    (data : ∀ e ∈ events, ∀ a ∈ e, a.isData = true → RAMWindow a.span.1 a.span.2)
    (valid : (bytes.all fun bytes => (decodeChunk bytes).any validPoly) = true)
    (certificate : ∀ (m : Machine) n, DecodeProfile m → n < bytes.length →
      ChunkImageDecodeAt polyInstruction decodeChunk bytes m n) :
    BorrowedSailTrace scope.protected s events out :=
  .fromPoly (Crypto.SHA512Block.RISCV64.BorrowedPolyTrace.fromPolyReplay path loaded entry placed held rights data valid certificate)

theorem BorrowedPhase.fromPoly {P : Addr → Prop} {s out}
    (phase : Crypto.SHA512Block.RISCV64.BorrowedPolyPhase P s out) : BorrowedPhase P s out := by
  obtain ⟨events, trace⟩ := phase
  exact ⟨events, .fromPoly trace⟩

theorem borrowedSegment {bytes : List (Array UInt8)} {code : List Op} {s : CPU}
    {scope : BorrowScope} (place : SegmentAccess bytes code s (execute code s))
    (checked : checkFragment bytes 0 code = true)
    (held : ∀ j < byteLength bytes + 2, scope.protected (s.pc + BitVec.ofNat 64 j))
    (rights : ScopedPermissions scope s.mem)
    (valid : (bytes.all fun bytes => (decodeChunk bytes).any validPoly) = true)
    (decode : ∀ (m : Machine) n, DecodeProfile m → n < bytes.length →
      ChunkImageDecodeAt polyInstruction decodeChunk bytes m n) :
    ∃ events, BorrowedSailTrace scope.protected s events (execute code s) := by
  obtain ⟨events, path⟩ := fragment_replay checked (by simp) place.imageBytes place.executable place.grants
  exact ⟨events, BorrowedSailTrace.fromPolyReplay path place.imageBytes place.executable place.placement held rights
    (place.dataRAM events path) valid decode⟩

theorem borrowedSegmentFromPermissions {bytes : List (Array UInt8)} {code : List Op} {s : CPU}
    {scope : BorrowScope} (place : SegmentAccess bytes code s (execute code s))
    (checked : checkFragment bytes 0 code = true)
    (valid : (bytes.all fun bytes => (decodeChunk bytes).any validPoly) = true)
    (decode : ∀ (m : Machine) n, DecodeProfile m → n < bytes.length →
      ChunkImageDecodeAt polyInstruction decodeChunk bytes m n)
    (rights : ScopedPermissions scope s.mem) :
    BorrowedPhase scope.protected s (execute code s) := by
  have held (j : Nat) (bound : j < byteLength bytes + 2) :
      scope.protected (s.pc + BitVec.ofNat 64 j) :=
    rights.exec _ ((allPerm_true_iff _ _ _ _).mp place.placement.executable _ bound)
  exact borrowedSegment place checked held rights valid decode

def observePolyCode : List Op → CPU → List (List Access)
  | [], _ => []
  | op :: code, s => op.accesses s :: observePolyCode code (op.step s)

theorem observePolyCode_length (code : List Op) (s : CPU) : (observePolyCode code s).length = code.length := by
  induction code generalizing s with
  | nil => rfl
  | cons op tail ih => simp only [observePolyCode, List.length_cons, ih]


theorem observedPolyReplay {bytes : List (Array UInt8)} {base : Addr} {s out : CPU}
    {code : List Op} {events : List (List Access)} (path : Replay bytes base s code events out) :
    events = observePolyCode code s := by
  induction path with
  | nil => rfl
  | step _ _ _ ih => exact congrArg (List.cons _) ih

theorem borrowedSegment_observed {bytes : List (Array UInt8)} {code : List Op} {s : CPU}
    {scope : BorrowScope} (place : SegmentAccess bytes code s (execute code s))
    (checked : checkFragment bytes 0 code = true)
    (valid : (bytes.all fun bytes => (decodeChunk bytes).any validPoly) = true)
    (decode : ∀ (m : Machine) n, DecodeProfile m → n < bytes.length →
      ChunkImageDecodeAt polyInstruction decodeChunk bytes m n)
    (rights : ScopedPermissions scope s.mem) :
    BorrowedSailTrace scope.protected s (observePolyCode code s) (execute code s) := by
  have held (j : Nat) (bound : j < byteLength bytes + 2) :
      scope.protected (s.pc + BitVec.ofNat 64 j) :=
    rights.exec _ ((allPerm_true_iff _ _ _ _).mp place.placement.executable _ bound)
  obtain ⟨events, path⟩ := fragment_replay checked (by simp) place.imageBytes place.executable place.grants
  rw [← observedPolyReplay path]
  exact BorrowedSailTrace.fromPolyReplay path place.imageBytes place.executable place.placement held rights
    (place.dataRAM events path) valid decode

theorem observePoly_eq (code : List Op) (s : CPU) :
    observePolyCode code s = Crypto.Poly1305.RISCV64.observations code s := by
  induction code generalizing s with
  | nil => rfl
  | cons op tail ih =>
    exact congrArg (List.cons (op.accesses s)) (ih (op.step s))

end Crypto.Ed25519.PublicKey.RISCV64
