import Proofs.KzgCellChallenge.RISCVScheduleSegment
import Proofs.KzgCellChallenge.RISCVAfterHash

namespace Crypto.Kzg.CellChallenge.RISCV64

open Crypto.Baseline Crypto.RISCV64.SailPort
open Crypto.Kzg.Challenge.RISCV64 (replay_permissions replay_frame)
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

theorem Code.shared (image : Image) (base work : Addr) (i : Code) :
    i.region image base ∈ codeRegions image base work := by
  cases i <;> simp [Code.region, Code.bytes, Code.address, codeRegions, codeRegion,
    Crypto.Kzg.FrFromDigest.RISCV64.imageRegion, Crypto.Kzg.FrFromDigest.RISCV64.Image.address,
    Crypto.Kzg.FrFromDigest.RISCV64.Image.bytes]

private instance chunkPackedDecidable (chunk : Array UInt8) : Decidable (ChunkPacked chunk) :=
  inferInstanceAs (Decidable (_ = _))

theorem Code.packed (image : Image) (i : Code) : ∀ chunk ∈ i.bytes image, ChunkPacked chunk := by
  cases i <;> cases image <;> decide +kernel

theorem FullInvocation.held_image {image : Image} {base : Addr} (c : FullInvocation image base)
    (i : Code) (j : Nat) (within : j < byteLength (i.bytes image) + 2) :
    c.toInvocation.scope.protected (i.address image base + BitVec.ofNat 64 j) :=
  let member := List.mem_append_right c.request.shared (i.shared image base (c.cpu.reg 12#5))
  .inl ⟨_, member, caller_region_contains_offset _ (c.geometry.valid _ (List.mem_append_left _ member)) j within⟩

structure SharedFrame {image : Image} {base : Addr} (c : FullInvocation image base) (s : CPU) : Prop where
  cells : ∀ p, c.toInvocation.scope.shared p → s.mem.cells p = c.cpu.mem.cells p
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
  have notOwned : ¬c.toInvocation.scope.exclusive p := by
    obtain ⟨r, rMem, rHit⟩ := held
    rintro ⟨w, wMem, wHit⟩
    exact c.geometry.readWrite w wMem r rMem p ⟨wHit, rHit⟩
  exact (replay_frame path rights p notOwned).trans (before.cells p held)

structure FullInvocation.Placement {image : Image} {base : Addr} (c : FullInvocation image base) : Prop where
  ram : ∀ r ∈ shared c.request (codeRegions image base (c.cpu.reg 12#5)) ++
      exclusive c.args (c.cpu.reg 10#5) (c.cpu.reg 12#5) (frame c.cpu), RAMWindow r.base r.bytes
  hashExecutable : c.cpu.mem.canExec (shaBase image base) (Crypto.RISCV64.codeEnd + 2) = true

theorem SharedFrame.after_sha {image : Image} {base : Addr} {c : FullInvocation image base}
    {s inner out : CPU} {head sha : List (List Crypto.RISCV64.Access)}
    (h : NativeHashLinked c.toInvocation s inner out head sha) (before : SharedFrame c inner) :
    SharedFrame c out := by
  refine ⟨?_, fun p => (h.path.perm p).trans (before.permissions p)⟩
  intro p held
  obtain ⟨r, member, hit⟩ := held
  let work := c.args.work (c.cpu.reg 12#5)
  let stack := frame c.cpu
  have wm : work ∈ exclusive c.args (c.cpu.reg 10#5) (c.cpu.reg 12#5) stack := by simp [work, exclusive]
  have sm : stack ∈ exclusive c.args (c.cpu.reg 10#5) (c.cpu.reg 12#5) stack := by simp [exclusive]
  have ov := c.geometry.valid work (List.mem_append_right _ wm)
  have sv := c.geometry.valid stack (List.mem_append_right _ sm)
  have noStack : ¬(Crypto.RISCV64.callerStack inner).Contains p := by
    rw [sha_stack h.abi]
    exact fun inside => c.geometry.readWrite _ sm _ member p
      ⟨Crypto.HMACSHA256.regionSlice_inside _ _ _ sv (by change _ ≤ 592; decide) p inside, hit⟩
  have outEq : Crypto.RISCV64.callerOutput inner = c.args.digest (c.cpu.reg 12#5) :=
    congrArg (fun a : Addr => (⟨a,32⟩ : Region)) h.abi.output
  have noOut : ¬(Crypto.RISCV64.callerOutput inner).Contains p := by
    rw [outEq]
    exact fun inside => c.geometry.readWrite _ wm _ member p ⟨digest_inside ov p inside, hit⟩
  exact (h.result.frame p noStack noOut).trans (before.cells p ⟨r, member, hit⟩)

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
    · exact c.placement.executable
    · exact c.digestImage.executable .canonical
    · exact c.digestImage.executable .multiply
  have member := List.mem_append_right c.request.shared (i.shared image base (c.cpu.reg 12#5))
  have valid := c.geometry.valid _ (List.mem_append_left _ member)
  refine ⟨?_, ⟨geom.ram _ (List.mem_append_left _ member), ?_, i.packed image⟩⟩
  · intro off h
    have hit := caller_region_contains_offset (i.region image base) valid off (by change _ < _ + 2; omega)
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ (eq.cells _ ⟨_, member, hit⟩))).trans (source off h)
  · unfold Arm64.Memory.canExec
    rw [allPerm_eq_of_perm eq.permissions (·.x) _ _]
    exact executable

theorem placed_byte {image : Image} {base : Addr} {c : FullInvocation image base}
    (geom : c.Placement) (p : Addr) (held : c.toInvocation.scope.protected p) : RAMWindow p 1 := by
  have ext : ∃ r ∈ shared c.request (codeRegions image base (c.cpu.reg 12#5)) ++ exclusive c.args (c.cpu.reg 10#5) (c.cpu.reg 12#5) (frame c.cpu), r.Contains p := by
    rcases held with a | b
    · obtain ⟨r, member, hit⟩ := a
      exact ⟨r, List.mem_append_left _ member, hit⟩
    · obtain ⟨r, member, hit⟩ := b
      exact ⟨r, List.mem_append_right _ member, hit⟩
  obtain ⟨r, member, hit⟩ := ext
  obtain ⟨off, rfl⟩ := Crypto.ARM64.Imported.disclosure_region_offset r p hit
  exact (geom.ram _ member).offset (k := off.val) (size := 1) (by have := off.isLt; omega) (by decide)

end Crypto.Kzg.CellChallenge.RISCV64
