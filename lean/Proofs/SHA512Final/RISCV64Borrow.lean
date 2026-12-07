import Proofs.SHA512Final.RISCV64Dispatch
import Proofs.SHA512Blocks.RISCV64OrdinaryFinalAdmission

namespace Crypto.SHA512Final.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.Baseline (BorrowScope Region)
open Crypto.ARM64.Imported (caller_region_read caller_region_write caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions allPerm_eq_of_perm)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText BorrowedPhase BorrowedSailTrace forwardEven)
open Crypto.Reference.SHA512Block (roundConstant)
open Crypto.Reference.SHA512Final (Input)
open Crypto.SHA512Block.RISCV64 (wordOffset)
open Crypto.SHA512Blocks.RISCV64 (Subcall NativeMemory localBase local_saved_base)
open Crypto.SHA512Blocks.RISCV64.Caller

structure BorrowEntry (base : Addr) (s : CPU) (input : Input) : Prop
    extends DispatchEntry base s input where
  fullStackRAM : RAMWindow (stackRegion s).base 864
  stateRAM : RAMWindow (context s).base 200
  imageRAM : RAMWindow base 2504
  blocksText : CallerText Crypto.SHA512Blocks.Image.RISCV64 (base + 320#64) 1540 s
  stackRead : ∀ p, (stackRegion s).Contains p → s.mem.canRead p 1 = true
  fullStackWrite : ∀ p, (stackRegion s).Contains p → s.mem.canWrite p 1 = true
  stateRead : ∀ p, (context s).Contains p → s.mem.canRead p 1 = true
  stateWrite : ∀ p, (context s).Contains p → s.mem.canWrite p 1 = true
  imageRead : ∀ p, (imageRegion base).Contains p → s.mem.canRead p 1 = true
  imageImmutable : ∀ p, (imageRegion base).Contains p → ((s.mem.perm p).w && !(s.mem.perm p).x) = false
  imageAligned : base.toNat % 8 = 0
  table : ∀ i : Fin 80, s.mem.read64 (base + 1864#64 + wordOffset i.val) = roundConstant i

set_option maxRecDepth 16384 in
theorem extra_call_replays {base s input} (entry : DispatchEntry base s input)
    (scope : BorrowScope) (permissions : ScopedPermissions scope s.mem) (long : 112 ≤ input.count.toNat % 128) :
    BorrowedPhase scope.protected s (extraEntry (chosen s input)) := by
  obtain ⟨head, selected⟩ := selection_replays entry.toPaddingEntry scope permissions
  let places := extra_dispatch entry scope permissions long
  obtain ⟨tail, next⟩ := BorrowedPhase.fromSeed (extraDispatch_borrowed places.buffers places.call)
    (permissions.preserved selected.permissions)
  exact ⟨head ++ tail, selected.append next⟩

private theorem stackCount (sp : Addr) : sp - 112#64 + 104#64 = sp - 864#64 + 856#64 := by bv_omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem blocks_borrow {base s core input} {events}
    (entry : BorrowEntry base s input) (scope : BorrowScope)
    (path : BorrowedSailTrace scope.protected s events core)
    (site : BlocksSite base s core)
    (count : core.mem.read64 (core.reg 12#5) = 1#64)
    (returnEven : (core.reg 1#5).toNat % 2 = 0) : Subcall core 1#64 := by
  let stack := stackRegion s
  let ctx := context s
  let image := imageRegion base
  have geo := block_geometry entry.toGeometry site
  have frameAt : localBase core = stack.base := by
    change core.reg 2#5 - 752#64 = s.reg 2#5 - 864#64
    rw [site.stack, BitVec.sub_sub]
    rfl
  have text : CallerText Crypto.SHA512Blocks.Image.RISCV64 core.pc 1540 core := site.pc.symm ▸ entry.blocksText.native path
  have frameAlign : (localBase core).toNat % 8 = 0 := by
    rw [frameAt]
    change (s.reg 2#5 - 864#64).toNat % 8 = 0
    rw [BitVec.toNat_sub]
    have a := entry.stackAligned
    change (2^64 - 864 + (s.reg 2#5).toNat) % 2^64 % 8 = 0
    omega
  have readSpan (r : Region) (valid : r.Valid)
      (read : ∀ p, r.Contains p → s.mem.canRead p 1 = true)
      (off len : Nat) (fit : off + len ≤ r.bytes) :
      core.mem.canRead (r.base + BitVec.ofNat 64 off) len = true :=
    path.keepsRead _ _ (caller_region_read s.mem r valid read off len fit)
  have writeSpan (r : Region) (valid : r.Valid)
      (write : ∀ p, r.Contains p → s.mem.canWrite p 1 = true)
      (off len : Nat) (fit : off + len ≤ r.bytes) :
      core.mem.canWrite (r.base + BitVec.ofNat 64 off) len = true := by
    change core.mem.allPerm (fun p => p.w && !p.x) _ _ = true
    rw [allPerm_eq_of_perm path.permissions]
    exact caller_region_write s.mem r valid write off len fit
  have tableAt : core.pc + 1544#64 = base + 1864#64 := by
    rw [site.pc, BitVec.add_assoc]
    rfl
  have countAt : core.reg 12#5 = stack.base + 856#64 := site.count.trans (stackCount _)
  have native : NativeMemory core 1 := by
    refine ⟨text, site.pc.symm ▸ forwardEven base 320 entry.aligned (by decide),
      ?_, frameAlign, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, geo.alignment.2.2, ?_⟩
    · rw [frameAt]
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
        entry.fullStackRAM.offset (k := 0) (size := 752) (by decide) (by decide)
    · intro j fit
      rw [frameAt]
      exact readSpan stack entry.stackValid entry.stackRead j 1 (by change j + 1 ≤ 864; omega)
    · intro j fit
      rw [frameAt]
      exact writeSpan stack entry.stackValid entry.fullStackWrite j 1 (by change j + 1 ≤ 864; omega)
    · rw [← local_saved_base core, frameAt]
      exact writeSpan stack entry.stackValid entry.fullStackWrite 640 104 (by change 640 + 104 ≤ 864; decide)
    · rw [site.state]
      refine ⟨?_, entry.contextAligned, ?_⟩
      · simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
          entry.stateRAM.offset (k := 0) (size := 64) (by decide) (by decide)
      · intro i fit
        exact readSpan ctx entry.contextValid entry.stateRead (8 * i) 8 (by change 8 * i + 8 ≤ 200; omega)
    · intro i fit
      rw [site.state]
      exact writeSpan ctx entry.contextValid entry.stateWrite (8 * i) 8 (by change 8 * i + 8 ≤ 200; omega)
    · rw [tableAt]
      refine ⟨entry.imageRAM.offset (k := 1864) (size := 640) (by decide) (by decide),
        aligned_add _ _ entry.imageAligned (by decide), ?_⟩
      intro i fit
      rw [wordOffset, BitVec.add_assoc, ← show BitVec.ofNat 64 1864 = 1864#64 from rfl, ← BitVec.ofNat_add]
      exact readSpan image entry.imageValid entry.imageRead _ 8 (by change 1864 + 8 * i + 8 ≤ 2504; omega)
    · rw [site.data]
      exact entry.bufferRAM
    · intro j fit
      rw [site.data, BitVec.add_assoc, ← show BitVec.ofNat 64 72 = 72#64 from rfl, ← BitVec.ofNat_add]
      exact readSpan ctx entry.contextValid entry.stateRead _ 1
        (by change 72 + j + 1 ≤ 200; change j < 128 at fit; omega)
    · rw [site.count]
      exact entry.countSlot
    · rw [countAt]
      exact readSpan stack entry.stackValid entry.stackRead 856 8 (by change 856 + 8 ≤ 864; decide)
  have table (i : Fin 80) :
      core.mem.read64 (core.pc + 1544#64 + wordOffset i.val) = roundConstant i := by
    rw [tableAt]
    refine Eq.trans ?_ (entry.table i)
    apply read64_eq_of_cells
    intro j
    apply path.keepsUnwritable
    apply entry.imageImmutable
    rw [wordOffset, BitVec.add_assoc, BitVec.add_assoc, ← show BitVec.ofNat 64 1864 = 1864#64 from rfl,
      ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    exact caller_region_contains_offset image entry.imageValid _
      (by change 1864 + (8 * i.val + j.val) < 2504; have := i.isLt; have := j.isLt; omega)
  exact ⟨geo, native, count, returnEven, table⟩

set_option maxRecDepth 16384 in
theorem extra_borrow {base s input} (entry : BorrowEntry base s input)
    (scope : BorrowScope) (permissions : ScopedPermissions scope s.mem) (long : 112 ≤ input.count.toNat % 128) :
    Subcall (extraEntry (chosen s input)) 1#64 := by
  let phase := extra_dispatch entry.toDispatchEntry scope permissions long
  obtain ⟨_, path⟩ := extra_call_replays entry.toDispatchEntry scope permissions long
  have ret : ((extraEntry (chosen s input)).reg 1#5).toNat % 2 = 0 :=
    phase.link.symm ▸ forwardEven base 108 entry.aligned (by decide)
  exact blocks_borrow entry scope path phase.site phase.one ret

end Crypto.SHA512Final.RISCV64
