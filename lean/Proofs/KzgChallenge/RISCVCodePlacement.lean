import Proofs.KzgChallenge.RISCVScheduleSegment

namespace Crypto.Kzg.Challenge.RISCV64

open Crypto.Baseline Crypto.RISCV64.SailPort
open Crypto.RISCV64 (Addr CPU)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions allPerm_eq_of_perm)
open Crypto.Poly1305.RISCV64 (Op Replay loaded)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)

inductive Code
  | wrapper | digest | multiply
  deriving DecidableEq

def Code.bytes (image : Image) : Code → List (Array UInt8)
  | .wrapper => image.chunks
  | .digest => Crypto.Kzg.FrFromDigest.riscvInstructions
  | .multiply => Crypto.Kzg.FrMul.riscvInstructions

def Code.address (image : Image) (base : Addr) : Code → Addr
  | .wrapper => base
  | .digest => digestBase image base
  | .multiply => Crypto.Kzg.FrFromDigest.RISCV64.multiplyBase (digestBase image base)

def Code.region (image : Image) (base : Addr) (i : Code) : Region :=
  ⟨i.address image base, byteLength (i.bytes image) + 2⟩

theorem Code.shared (image : Image) (base : Addr) (s : CPU) (i : Code) :
    i.region image base ∈ sharedRegions image base s := by
  cases i <;> simp [Code.region, Code.bytes, Code.address, sharedRegions, codeRegion,
    Crypto.Kzg.FrFromDigest.RISCV64.imageRegion, Crypto.Kzg.FrFromDigest.RISCV64.Image.address,
    Crypto.Kzg.FrFromDigest.RISCV64.Image.bytes]

private instance chunkPackedDecidable (chunk : Array UInt8) : Decidable (ChunkPacked chunk) :=
  inferInstanceAs (Decidable (_ = _))

theorem Code.packed (image : Image) (i : Code) : ∀ chunk ∈ i.bytes image, ChunkPacked chunk := by
  cases i <;> cases image <;> decide +kernel

theorem FullInvocation.held_image {image : Image} {base : Addr} (c : FullInvocation image base)
    (i : Code) (j : Nat) (within : j < byteLength (i.bytes image) + 2) :
    (scope image base c.cpu).protected (i.address image base + BitVec.ofNat 64 j) :=
  let member := i.shared image base c.cpu
  .inl ⟨_, member, caller_region_contains_offset _ (c.valid _ (List.mem_append_left _ member)) j within⟩

structure SharedFrame {image : Image} {base : Addr} (c : FullInvocation image base) (s : CPU) : Prop where
  cells : ∀ p, (scope image base c.cpu).shared p → s.mem.cells p = c.cpu.mem.cells p
  permissions : ∀ p, s.mem.perm p = c.cpu.mem.perm p

theorem SharedFrame.initial {image : Image} {base : Addr} (c : FullInvocation image base) :
    SharedFrame c c.cpu := ⟨fun _ _ => rfl, fun _ => rfl⟩

theorem SharedFrame.replay {image : Image} {base : Addr} {c : FullInvocation image base} {s out : CPU}
    (before : SharedFrame c s) {bytes : List (Array UInt8)} {addr : Addr}
    {ops : List Op} {events : List (List Crypto.RISCV64.Access)} (path : Replay bytes addr s ops events out) :
    SharedFrame c out := by
  have rights := c.permissions.preserved before.permissions
  refine ⟨?_, fun p => (replay_permissions path p).trans (before.permissions p)⟩
  intro p held
  have notOwned : ¬(scope image base c.cpu).exclusive p := by
    obtain ⟨r, rMem, rHit⟩ := held
    rintro ⟨w, wMem, wHit⟩
    exact c.borrow w wMem r rMem p ⟨wHit, rHit⟩
  exact (replay_frame path rights p notOwned).trans (before.cells p held)

theorem SharedFrame.after_sha {image : Image} {base : Addr} {c : FullInvocation image base}
    {w inner out : CPU} {ops : List Op} {head sha : List (List Crypto.RISCV64.Access)}
    (h : HashPath c.toInvocation w ops head sha inner out) : SharedFrame c out :=
  ⟨fun p hp => hash_shared h p hp, fun p => (h.serial.perm p).trans (replay_permissions h.wrapper p)⟩

theorem placed_code {image : Image} {base : Addr} {c : FullInvocation image base}
    (geom : c.Placement) {s : CPU} (eq : SharedFrame c s) (i : Code) :
    loaded (i.bytes image) (i.address image base) s ∧
      ChunkCodePlacement (i.bytes image) (i.address image base) s.mem := by
  have source : loaded (i.bytes image) (i.address image base) c.cpu := by
    cases i
    · exact c.wrapper
    · exact c.digestImage.code .canonical
    · exact c.digestImage.code .multiply
  have executable : c.cpu.mem.canExec (i.address image base) (byteLength (i.bytes image) + 2) = true := by
    cases i
    · exact c.wrapperExecutable
    · exact geom.digestExecutable .canonical
    · exact geom.digestExecutable .multiply
  have member := i.shared image base c.cpu
  have valid := c.valid _ (List.mem_append_left _ member)
  refine ⟨?_, ⟨geom.ram _ (List.mem_append_left _ member), ?_, i.packed image⟩⟩
  · intro off h
    have hit := caller_region_contains_offset (i.region image base) valid off (by change _ < _ + 2; omega)
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ (eq.cells _ ⟨_, member, hit⟩))).trans (source off h)
  · unfold Arm64.Memory.canExec
    rw [allPerm_eq_of_perm eq.permissions (·.x) _ _]
    exact executable

theorem placed_byte {image : Image} {base : Addr} {c : FullInvocation image base}
    (geom : c.Placement) (p : Addr) (held : (scope image base c.cpu).protected p) : RAMWindow p 1 := by
  have ext : ∃ r ∈ sharedRegions image base c.cpu ++ exclusiveRegions c.cpu, r.Contains p := by
    rcases held with a | b
    · obtain ⟨r, member, hit⟩ := a
      exact ⟨r, List.mem_append_left _ member, hit⟩
    · obtain ⟨r, member, hit⟩ := b
      exact ⟨r, List.mem_append_right _ member, hit⟩
  obtain ⟨r, member, hit⟩ := ext
  obtain ⟨off, rfl⟩ := Crypto.ARM64.Imported.disclosure_region_offset r p hit
  exact (geom.ram _ member).offset (k := off.val) (size := 1) (by have := off.isLt; omega) (by decide)

end Crypto.Kzg.Challenge.RISCV64
