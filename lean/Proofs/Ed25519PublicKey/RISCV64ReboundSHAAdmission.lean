import Proofs.Ed25519PublicKey.RISCV64ReboundSHAImage
import Proofs.Ed25519PublicKey.RISCV64ReboundExpansionAdmission

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.Poly1305.RISCV64 (PublicFlow)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.SHA512Blocks.RISCV64.Caller (instructionSections callMemory)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (caller_region_contains_offset)

private theorem sectionFits : ∀ fragment ∈ instructionSections, fragment.1 + byteLength fragment.2 + 2 ≤ 3032 := by
  intro fragment membership
  unfold instructionSections at membership
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at membership
  rcases membership with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem shaExecutable (s : CPU) (image : RootSHAImageMemory s) :
    ∀ fragment ∈ instructionSections, ∀ i < byteLength fragment.2 + 2,
      (rvAuthority s).executable (s.pc - 3040#64 + BitVec.ofNat 64 (fragment.1 + i)) := by
  intro fragment membership i fit
  have span := sectionFits fragment membership
  have valid : (reboundRVImage s).Valid := image.ram.noWrap
  exact .inl (.inr (caller_region_contains_offset _ valid _ (by change fragment.1 + i < 3032; omega)))

set_option maxRecDepth 8192 in
private theorem reboundTail {s call : CPU} {P : Addr → Prop} {es}
    (exp : ReboundCallerExpandMemory s)
    (layout : ReboundSeedLayoutAt s call)
    (frame : PointByteArea s (s.reg 2#5 - 1664#64) 1664)
    (path : BorrowedSailTrace P s es call) :
    ExpandAfterSeedMemory (s.pc + 880#64) call := by
  let floor := s.reg 2#5 - 1664#64
  have stack : call.reg 2#5 + 64#64 = floor + 1248#64 := by
    rw [layout.stack]
    simp only [floor, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  have desc := congrArg Crypto.Baseline.Region.base layout.output
  have output : call.reg 11#5 = floor + 1360#64 := desc
  have even := forwardEven s.pc 880 exp.entry.pcEven (by decide)
  have digest := (frame.slice 1360 32 (by decide) (by decide) (by decide)).copy path.permissions path.keepsRead
  have saved := (frame.slice 1248 104 (by decide) (by decide) (by decide)).copy path.permissions path.keepsRead
  have link : call.reg 1#5 = s.pc + 880#64 + 78#64 := by rw [layout.link, BitVec.add_assoc]; rfl
  refine ⟨exp.text.native path, link, even, layout.savedOutput, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact output.symm ▸ digest.ram
  · rw [output]
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using digest.read 0 (by decide)
  · rw [output]; exact digest.read 31 (by decide)
  · rw [output]
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using digest.write 0 (by decide)
  · rw [output]; exact digest.write 31 (by decide)
  · exact stack.symm ▸ saved.ram
  · exact stack.symm ▸ saved.aligned
  · exact stack.symm ▸ saved.read

set_option maxRecDepth 16384 in
set_option maxHeartbeats 9000000 in
theorem reboundExpandForRoot {s : CPU} {seed : Vector UInt8 32}
    (r : ReboundLateResources s) (exp : ReboundCallerExpandMemory s) (image : RootSHAImageMemory s)
    (aligned : s.pc.toNat % 8 = 0)
    (bytes : ∀ i : Fin 32, s.mem.read8 (s.reg 10#5 + BitVec.ofNat 64 i.val) = seed[i.val].toBitVec)
    (rights : ScopedPermissions (reboundRVScope s) s.mem)
    (machine : Machine) (board : ScalarBoard machine) (loaded : StateAgrees machine s) :
    Nonempty (ReboundExpandEntry (s.pc + 880#64) (s.pc - 3040#64) (reboundRVScope s) (publicKeyExpandEntry s) seed) := by
  let expand := publicKeyExpandEntry s
  let call := reboundHashEntry expand
  let prepare := reboundExpandPrefix_placement s exp
  have data := reboundExpand_seedInput s seed r.geometry bytes
  have layout := reboundSeedLayout data
  have same : PublicFlow [0, 2, 10, 11] s s := ⟨rfl, fun _ _ => rfl⟩
  obtain ⟨_, begun, _, _, _⟩ := reboundRootExpandEntry_matched exp.entry exp.entry rights rights same
  have entryRights : ScopedPermissions (reboundRVScope s) expand.mem := rights.preserved begun.permissions
  have common : PublicFlow [0, 2, 10, 11] expand expand := ⟨rfl, fun _ _ => rfl⟩
  obtain ⟨_, handed, _, _, _⟩ := reboundExpandSetup_matched prepare prepare entryRights entryRights common
  have reach : BorrowedSailTrace (reboundRVScope s).protected s _ call := begun.append handed
  have valid : (stackRegion (s.reg 2#5) 1664).Valid := r.geometry.stackValid
  have space : 1664 ≤ (s.reg 2#5).toNat := r.geometry.available
  have inImage : (reboundRVImage s).Valid := image.ram.noWrap
  have stackRead : ∀ p, (stackRegion (s.reg 2#5) 1664).Contains p → (rvAuthority s).readable p :=
    fun _ h => .inr (.inl h)
  have stackWrite : ∀ p, (stackRegion (s.reg 2#5) 1664).Contains p → (rvAuthority s).writable p :=
    fun _ h => .inl h
  have wholeRead : ∀ p, (reboundRVImage s).Contains p → (rvAuthority s).readable p := fun _ h => .inl (.inr h)
  have regions := reboundSHA_regions s _ exp.entry.stackAligned space inImage image.separateStack stackRead stackWrite wholeRead
  have baseValid : 3040 ≤ s.pc.toNat := by
    have noWrap := image.ram.noWrap
    have origin : 2147483648 ≤ (s.pc - 3040#64).toNat := image.ram.1
    have endAddr : (s.pc - 3040#64).toNat + 3032 ≤ 4294967296 := image.ram.2
    by_contra! smaller
    rw [BitVec.toNat_sub] at endAddr
    change (2^64 - 3040 + s.pc.toNat) % 2^64 + 3032 ≤ 4294967296 at endAddr
    rw [Nat.mod_eq_of_lt (by omega : 2^64 - 3040 + s.pc.toNat < 2^64)] at endAddr
    omega
  have caller := reboundSHA_entry data regions aligned exp.entry.stackAligned space (shaExecutable s image)
    (reboundSHAImage_follows image reach) baseValid
  obtain ⟨run⟩ := reboundSeed_fromSailPrefix reach machine board loaded caller (reboundSHA_RAM layout image r.frame valid)
    image.ram (reboundSHA_physical layout image r.frame valid reach caller) (reboundSHA_inclusion layout valid)
  exact ⟨⟨prepare, run, reboundTail exp layout r.frame reach, entryRights⟩⟩

end Crypto.Ed25519.PublicKey.RISCV64
