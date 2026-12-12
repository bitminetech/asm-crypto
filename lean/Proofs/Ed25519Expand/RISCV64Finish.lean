import Proofs.Ed25519Expand.RISCV64Child

namespace Crypto.Ed25519.Expand.RISCV64

open Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace ReboundSeedCall reboundSeed_fromSailPrefix)
open Crypto.HMACSHA256 (stackRegion stackRegion_slice regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.Poly1305.RISCV64 (PublicFlow savedBase)
open Crypto.RISCV64 (Addr CPU)
open Crypto.RISCV64.SailPort
open Crypto.SHA512Block.RISCV64 (wordOffset)

private theorem windowByte (r : Region) (window : RAMWindow r.base r.bytes)
    (p : Addr) (h : r.Contains p) : RAMWindow p 1 := by
  exact ⟨by have := window.1; have := h.1; omega, by have := window.2; have := h.2; omega⟩

private theorem Invocation.childRAM {base} (c : Invocation base) :
    ∀ p, c.childMemory.scope.protected p → RAMWindow p 1 := by
  intro p
  rintro ((input | image) | (output | frame))
  · exact windowByte c.memory.frame c.frameRAM p
      (regionSlice_inside _ _ _ c.layout.frameValid (by change _ ≤ 1360; decide) p (c.childRegions.1 ▸ input))
  · exact windowByte c.memory.sha c.shaRAM p (c.childRegions.2.2.2 ▸ image)
  · exact windowByte c.memory.output c.outputRAM p (c.childRegions.2.1 ▸ output)
  · exact windowByte c.memory.frame c.frameRAM p
      (regionSlice_inside _ _ _ c.layout.frameValid (by change _ ≤ 1360; decide) p (c.childRegions.2.2.1 ▸ frame))

private theorem Invocation.afterSeed {base es} (c : Invocation base)
    (path : BorrowedSailTrace c.memory.scope.protected c.view es c.child) :
    ExpandAfterSeedMemory base c.child := by
  have facts := c.childControl
  have dst := facts.2.2.2.1
  have address : c.child.reg 2#5 + 64#64 = c.view.reg 2#5 - 1360#64 + 1248#64 := by
    rw [facts.2.1]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have low := caller_region_contains_offset c.memory.output c.layout.outputValid 0 (by change 0 < 64; decide)
  have high := caller_region_contains_offset c.memory.output c.layout.outputValid 31 (by change 31 < 64; decide)
  refine ⟨c.code.native path, facts.2.2.2.2.2, by have := c.aligned; omega, facts.2.2.2.2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [dst]; exact c.outputRAM.prefix (by decide)
  · rw [dst]
    apply path.keepsRead
    exact c.memory.readOne c.layout _ _ (.inr (.inr (.inl ⟨rfl, by simpa using low⟩)))
  · rw [dst]
    exact path.keepsRead _ _ (c.memory.readOne c.layout _ _ (.inr (.inr (.inr ⟨rfl, high⟩))))
  · rw [dst]
    unfold Arm64.Memory.canWrite
    rw [allPerm_eq_of_perm path.permissions]
    exact c.memory.writeOne c.layout _ _ (.inl (by simpa using low))
  · rw [dst]
    unfold Arm64.Memory.canWrite
    rw [allPerm_eq_of_perm path.permissions]
    exact c.memory.writeOne c.layout _ _ (.inl high)
  · rw [address]; exact c.frameRAM.offset (k := 1248) (size := 104) (by decide) (by decide)
  · rw [address, ← show BitVec.ofNat 64 1248 = 1248#64 from rfl]
    have e := congrArg Region.base (stackRegion_slice (c.view.reg 2#5) 1360 1248 104 (by decide))
    change c.view.reg 2#5 - 1360#64 + BitVec.ofNat 64 1248 = c.view.reg 2#5 - 112#64 at e
    rw [e]
    have := Crypto.HMACSHA256.stackRegion_aligned (c.view.reg 2#5) 112 c.stackAlign (by decide)
      (by have bounds : 1360 ≤ (c.view.reg 2#5).toNat := c.space; omega)
    change (c.view.reg 2#5 - 112#64).toNat % 16 = 0 at this
    omega
  · intro j h
    rw [address, BitVec.add_assoc, ← BitVec.ofNat_add]
    apply path.keepsRead
    exact c.memory.readOne c.layout _ _ (.inr (.inl
      (caller_region_contains_offset c.memory.frame c.layout.frameValid (1248 + j) (by change 1248 + j < 1360; omega))))

theorem Invocation.rebound {base} (c : Invocation base) :
    Nonempty (ReboundExpandEntry base (shaBase base) c.memory.scope c.view c.seed) := by
  have flow : PublicFlow [0, 2, 10, 11] c.view c.view := ⟨rfl, fun _ _ => rfl⟩
  have rights := c.scoped c.cpu.mem
  obtain ⟨events, path, _, _, _⟩ :=
    reboundExpandSetup_matched c.placement c.placement rights rights flow
  have agree : StateAgrees (resumeRAM c.machine c.view.mem) c.view :=
    resumeRAM_registers c.machine c.cpu c.view.mem c.agreement.regs
  obtain ⟨child⟩ := reboundSeed_fromSailPrefix path _ (c.board.replaceRAM _) agree
    (c.childAdmitted path) c.childRAM c.shaRAM (c.narrowChild path) c.childProtected
  exact ⟨⟨c.placement, child, c.afterSeed path, rights⟩⟩

theorem Invocation.outputApart {base} (c : Invocation base) : SaveOutputApart c.view := by
  intro i j
  let p := savedBase c.view + wordOffset i.val + BitVec.ofNat 64 j.val
  let save := regionSlice c.memory.frame 1248 104
  have address : save.base = savedBase c.view :=
    congrArg Region.base (stackRegion_slice (c.view.reg 2#5) 1360 1248 104 (by decide))
  have inSave : save.Contains p := by
    have byte := caller_region_contains_offset save (regionSlice_valid _ _ _ c.layout.frameValid
      (by change 1248 + 104 ≤ 1360; decide)) (8 * i.val + j.val) (by
        change 8 * i.val + j.val < 104
        have := i.isLt
        have := j.isLt
        omega)
    simpa only [p, wordOffset, BitVec.ofNat_add, BitVec.add_assoc, address] using byte
  have held := regionSlice_inside _ _ _ c.layout.frameValid (by change 1248 + 104 ≤ 1360; decide) p inSave
  have apart : ¬ c.memory.output.Contains p := fun out => c.layout.outputFrame p ⟨out, held⟩
  refine ⟨apart, ?_, ?_⟩
  · intro eq
    change p = c.view.reg 11#5 at eq
    apply apart
    rw [eq]
    have low := caller_region_contains_offset c.memory.output c.layout.outputValid 0 (by change 0 < 64; decide)
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using low
  · intro eq
    change p = c.view.reg 11#5 + 31#64 at eq
    apply apart
    rw [eq]
    exact caller_region_contains_offset c.memory.output c.layout.outputValid 31 (by change 31 < 64; decide)

end Crypto.Ed25519.Expand.RISCV64
