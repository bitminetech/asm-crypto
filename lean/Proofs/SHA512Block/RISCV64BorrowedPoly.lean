import Proofs.SHA512Block.RISCV64SegmentAccess

namespace Crypto.SHA512Block.RISCV64

open LeanRV64D (instruction)
open Crypto.RISCV64 (Addr CPU Access)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.ARM64.Imported (address_reconstruct allPerm_true_iff)
open Crypto.Keccak256 (DecodedBytes byteLength)
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions within_scope permitted_access_borrow)

structure BorrowedPolyInstruction (P : Addr → Prop) (s : CPU) (op : Op) : Prop where
  code : ∀ j < 4, P (s.pc + BitVec.ofNat 64 j)
  fetch : FetchPlacement s.mem s.pc
  decoded : ∀ m : Machine, DecodeProfile m → ∃ ast,
    decodeFetched m (instructionBits s.mem s.pc) = some (op.width, .ok ast m) ∧
    polyInstruction (op.width, ast) = some op
  permitted : OperandMemory s (op.accesses s)
  within : ∀ a ∈ op.accesses s, a.Within P
  valid : validPoly op = true

inductive BorrowedPolyTrace (P : Addr → Prop) : CPU → List (List Access) → CPU → Prop where
  | nil (s : CPU) : BorrowedPolyTrace P s [] s
  | step {s out op events} :
    BorrowedPolyInstruction P s op →
    BorrowedPolyTrace P (op.step s) events out →
    BorrowedPolyTrace P s (op.accesses s :: events) out

theorem BorrowedPolyTrace.append {P : Addr → Prop} {s t out a b}
    (front : BorrowedPolyTrace P s a t) (back : BorrowedPolyTrace P t b out) :
    BorrowedPolyTrace P s (a ++ b) out := by
  induction front with
  | nil => exact back
  | step proof rest ih => exact .step proof (ih back)

def BorrowedPolyPhase (P : Addr → Prop) (s out : CPU) : Prop :=
  ∃ events, BorrowedPolyTrace P s events out

theorem BorrowedPolyPhase.trans {P : Addr → Prop} {s t out : CPU}
    (front : BorrowedPolyPhase P s t) (back : BorrowedPolyPhase P t out) : BorrowedPolyPhase P s out := by
  obtain ⟨a, h⟩ := front
  obtain ⟨b, k⟩ := back
  exact ⟨a ++ b, h.append k⟩

theorem BorrowedPolyTrace.permissions {P : Addr → Prop} {s out events}
    (path : BorrowedPolyTrace P s events out) (p : Addr) :
    out.mem.perm p = s.mem.perm p := by
  induction path with
  | nil => rfl
  | step proof tail ih => exact ih.trans (Op.permissions _ _ p)

theorem BorrowedPolyPhase.permissions {P : Addr → Prop} {s out}
    (phase : BorrowedPolyPhase P s out) (p : Addr) : out.mem.perm p = s.mem.perm p := by
  obtain ⟨_, path⟩ := phase
  exact path.permissions p

set_option maxRecDepth 8192 in
theorem BorrowedPolyTrace.fromPolyReplay {bytes : List (Array UInt8)} {base : Addr} {s out : CPU}
    {code : List Op} {events : List (List Access)} {scope : BorrowScope}
    (path : Replay bytes base s code events out) (loaded : loaded bytes base s)
    (entry : CodeGrants bytes base s) (placed : ChunkCodePlacement bytes base s.mem)
    (held : ∀ j < byteLength bytes + 2, scope.protected (base + BitVec.ofNat 64 j))
    (rights : ScopedPermissions scope s.mem)
    (data : ∀ e ∈ events, ∀ a ∈ e, a.isData = true → RAMWindow a.span.1 a.span.2)
    (valid : (bytes.all fun bytes => (decodeChunk bytes).any validPoly) = true)
    (certificate : ∀ (m : Machine) n, DecodeProfile m → n < bytes.length →
      ChunkImageDecodeAt polyInstruction decodeChunk bytes m n) :
    BorrowedPolyTrace scope.protected s events out := by
  induction path with
  | nil => exact .nil _
  | @step s out op code events fetched grants rest ih =>
    let off := (s.pc - base).toNat
    have position : s.pc = base + BitVec.ofNat 64 off := (address_reconstruct base s.pc).symm
    have bound : off < 2^64 := (s.pc - base).isLt
    have parsed : decodeAt bytes off = some op := by
      cases h : decodeAt bytes off with
      | none =>
        change (decodeAt bytes off).bind _ = some op at fetched
        rw [h] at fetched
        cases fetched
      | some prior =>
        have first := fetch_loaded loaded position bound h
        rw [fetched] at first
        rw [Option.some.inj first]
    obtain ⟨site⟩ := sail_parsed_site parsed
    have fetch := List.all_eq_true.mp grants _ (sail_head_fetch op s)
    have even : s.pc.toNat % 2 = 0 := by
      change (Access.fetch s.pc op.width).permitted s.mem = true at fetch
      simp only [Access.permitted, Bool.and_eq_true, beq_iff_eq] at fetch
      exact fetch.1
    obtain ⟨packed, place⟩ := placed.site_fetch site position even
    have membership : site.bytes ∈ bytes := by
      exact (congrArg (site.bytes ∈ ·) site.partition).mpr (by simp)
    have offset : off = byteLength site.before := by simpa using site.address
    have whole : byteLength bytes = off + site.bytes.size + byteLength site.after := by
      simpa [byteLength, offset, Nat.add_assoc] using congrArg byteLength site.partition
    have size : 2 ≤ site.bytes.size := by
      unfold ChunkPacked at packed
      split at packed <;> omega
    have ready : BorrowedPolyInstruction scope.protected s op := by
      refine ⟨?_, place, ?_, ⟨grants, data _ List.mem_cons_self⟩, ?_, ?_⟩
      · intro j bound
        rw [position, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact held _ (by omega)
      · intro m profile
        obtain ⟨ast, decoded, projected⟩ := certified_packed_chunk_fetched site loaded position packed
          (certificate m _ profile (DecodedBytes.live_chunk site loaded).1)
        exact ⟨ast, decoded, projected⟩
      · intro a observed
        exact within_scope (permitted_access_borrow rights a (List.all_eq_true.mp grants a observed))
      · simpa [site.decoded] using List.all_eq_true.mp valid _ membership
    have nextLoaded := loaded_after_instruction loaded entry grants
    have nextEntry : CodeGrants bytes base (op.step s) := by
      refine ⟨entry.align, ?_⟩
      apply (allPerm_true_iff _ _ _ _).mpr
      intro j fit
      rw [op.permissions]
      exact (allPerm_true_iff _ _ _ _).mp entry.executable j fit
    have nextPlacement : ChunkCodePlacement bytes base (op.step s).mem := by
      refine ⟨placed.window, ?_, placed.packed⟩
      apply (allPerm_true_iff _ _ _ _).mpr
      intro j fit
      rw [op.permissions]
      exact (allPerm_true_iff _ _ _ _).mp placed.executable j fit
    have nextRights := rights.preserved (op.permissions s)
    have tail := ih nextLoaded nextEntry nextPlacement nextRights (fun e seen => data e (List.mem_cons_of_mem _ seen))
    exact .step ready tail

theorem borrowedSegment {bytes : List (Array UInt8)} {code : List Op} {s : CPU}
    {scope : BorrowScope} (place : SegmentAccess bytes code s (execute code s))
    (checked : checkFragment bytes 0 code = true)
    (held : ∀ j < byteLength bytes + 2, scope.protected (s.pc + BitVec.ofNat 64 j))
    (rights : ScopedPermissions scope s.mem)
    (valid : (bytes.all fun bytes => (decodeChunk bytes).any validPoly) = true)
    (decode : ∀ (m : Machine) n, DecodeProfile m → n < bytes.length →
      ChunkImageDecodeAt polyInstruction decodeChunk bytes m n) :
    ∃ events, BorrowedPolyTrace scope.protected s events (execute code s) := by
  obtain ⟨events, path⟩ := fragment_replay checked (by simp) place.imageBytes place.executable place.grants
  exact ⟨events, BorrowedPolyTrace.fromPolyReplay path place.imageBytes place.executable place.placement held rights
    (place.dataRAM events path) valid decode⟩

theorem borrowedSegmentFromPermissions {bytes : List (Array UInt8)} {code : List Op} {s : CPU}
    {scope : BorrowScope} (place : SegmentAccess bytes code s (execute code s))
    (checked : checkFragment bytes 0 code = true)
    (valid : (bytes.all fun bytes => (decodeChunk bytes).any validPoly) = true)
    (decode : ∀ (m : Machine) n, DecodeProfile m → n < bytes.length →
      ChunkImageDecodeAt polyInstruction decodeChunk bytes m n)
    (rights : ScopedPermissions scope s.mem) :
    BorrowedPolyPhase scope.protected s (execute code s) := by
  have held (j : Nat) (bound : j < byteLength bytes + 2) :
      scope.protected (s.pc + BitVec.ofNat 64 j) :=
    rights.exec _ ((allPerm_true_iff _ _ _ _).mp place.placement.executable _ bound)
  exact borrowedSegment place checked held rights valid decode

/-- A composable serial phase that derives its exact Sail step certificates
from the call's stable permission scope. -/
def ScopedPolyPhase (scope : BorrowScope) (s out : CPU) : Prop :=
  ScopedPermissions scope s.mem → BorrowedPolyPhase scope.protected s out

theorem ScopedPolyPhase.refl (scope : BorrowScope) (s : CPU) : ScopedPolyPhase scope s s :=
  fun _ => ⟨[], .nil _⟩

theorem ScopedPolyPhase.trans {scope : BorrowScope} {s t out : CPU}
    (front : ScopedPolyPhase scope s t) (back : ScopedPolyPhase scope t out) :
    ScopedPolyPhase scope s out := fun rights =>
  let first := front rights
  first.trans (back (rights.preserved first.permissions))

theorem ScopedPolyPhase.loop {scope : BorrowScope} (n : Nat) (states : Nat → CPU)
    (steps : ∀ i : Fin n, ScopedPolyPhase scope (states i.val) (states (i.val + 1))) :
    ScopedPolyPhase scope (states 0) (states n) := by
  induction n with
  | zero => exact .refl scope _
  | succ n ih =>
    exact (ih (fun i => steps ⟨i.val, by omega⟩)).trans (steps ⟨n, by omega⟩)

theorem ScopedPolyPhase.segment {bytes : List (Array UInt8)} {code : List Op} {s : CPU}
    {scope : BorrowScope} (place : SegmentAccess bytes code s (execute code s))
    (checked : checkFragment bytes 0 code = true)
    (valid : (bytes.all fun bytes => (decodeChunk bytes).any validPoly) = true)
    (decode : ∀ (m : Machine) n, DecodeProfile m → n < bytes.length →
      ChunkImageDecodeAt polyInstruction decodeChunk bytes m n) :
    ScopedPolyPhase scope s (execute code s) :=
  borrowedSegmentFromPermissions place checked valid decode

end Crypto.SHA512Block.RISCV64
