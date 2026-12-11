import Proofs.SHA512Update.RISCV64FreshShortResult
import Proofs.SHA512Update.RISCV64Direct

namespace Crypto.SHA512Update.RISCV64

open Crypto.Baseline (Region)
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64 (aligned_add savedBase)
open Crypto.SHA512Blocks (EntryMemory Addresses)
open Crypto.SHA512Blocks.RISCV64 (Subcall NativeMemory addresses frame code constants link localBase local_saved_base)
open Crypto.SHA512Block.RISCV64 (wordOffset)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace CallerText forwardEven)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_read caller_region_write)
open Crypto.Reference.SHA512Block (roundConstant)

structure CompressorSite (base : Addr) (s core : CPU) (count : Addr) : Prop where
  pc : core.pc = base + 608#64
  stack : core.reg 2#5 = s.reg 2#5 - 112#64
  context : core.reg 10#5 = s.reg 10#5
  countPointer : core.reg 12#5 = core.reg 2#5 + 104#64
  countWord : core.mem.read64 (core.reg 12#5) = count
  returnEven : (core.reg 1#5).toNat % 2 = 0
  sourceRAM : RAMWindow (core.reg 11#5) (128 * count.toNat)
  sourceAligned : (core.reg 11#5).toNat % 8 = 0
  sourceReadable : ∀ j < 128 * count.toNat, s.mem.canRead (core.reg 11#5 + BitVec.ofNat 64 j) 1 = true
  sourceHash : ((addresses core).dataRegion count).Disjoint (regionSlice (contextRegion s) 0 64)
  sourceStack : ((addresses core).dataRegion count).Disjoint (stackRegion s)

set_option maxRecDepth 16384 in
theorem CallerMemory.compressor_admission {base s core message extent count events}
    (c : CallerMemory base s message extent) (g : CompressorSite base s core count)
    (path : BorrowedSailTrace (updateScope base s extent).protected s events core) :
    Subcall core count := by
  let ctx := contextRegion s
  let stack := stackRegion s
  let image := codeRegion base
  have contextFit : 0 + 64 ≤ ctx.bytes := by change 64 ≤ 200; decide
  have countFit : 856 + 8 ≤ stack.bytes := by change 864 ≤ 864; decide
  have frameFit : 0 + 752 ≤ stack.bytes := by change 752 ≤ 864; decide
  have codeFit : 608 + 1540 ≤ image.bytes := by change 2148 ≤ 2792; decide
  have tableFit : 2152 + 640 ≤ image.bytes := by change 2792 ≤ 2792; decide
  have contextAt : (addresses core).hashRegion = regionSlice ctx 0 64 := by
    change (⟨core.reg 10#5, 64⟩ : Region) = ⟨s.reg 10#5 + 0#64, 64⟩
    rw [g.context, BitVec.add_zero]
  have frameBase : localBase core = stack.base := by
    change core.reg 2#5 - 752#64 = s.reg 2#5 - 864#64
    rw [g.stack, BitVec.sub_sub]
    rfl
  have frameAt : frame core = regionSlice stack 0 752 := by
    change (⟨localBase core, 752⟩ : Region) = ⟨stack.base + 0#64, 752⟩
    rw [frameBase, BitVec.add_zero]
  have countBase : core.reg 12#5 = stack.base + 856#64 := by
    rw [g.countPointer, g.stack]
    change s.reg 2#5 - 112#64 + 104#64 = s.reg 2#5 - 864#64 + 856#64
    bv_omega
  have countAt : (addresses core).countRegion = regionSlice stack 856 8 :=
    congrArg (fun p : Addr => Region.mk p 8) countBase
  have textAt : code core = regionSlice image 608 1540 :=
    congrArg (fun p : Addr => Region.mk p 1540) g.pc
  have tableBase : core.pc + 1544#64 = base + 2152#64 := by
    rw [g.pc, BitVec.add_assoc]; rfl
  have tableAt : constants core = regionSlice image 2152 640 :=
    congrArg (fun p : Addr => Region.mk p 640) tableBase
  have hashIn (p : Addr) (h : (addresses core).hashRegion.Contains p) : ctx.Contains p :=
    regionSlice_inside _ _ _ c.context_valid contextFit p (contextAt ▸ h)
  have frameIn (p : Addr) (h : (frame core).Contains p) : stack.Contains p :=
    regionSlice_inside _ _ _ c.stack_valid frameFit p (frameAt ▸ h)
  have frameAlign : (localBase core).toNat % 8 = 0 := by
    rw [frameBase]
    change (s.reg 2#5 - 864#64).toNat % 8 = 0
    rw [BitVec.toNat_sub]
    have := c.stackAligned
    change (2^64 - 864 + (s.reg 2#5).toNat) % 2^64 % 8 = 0
    omega
  have countAlign : (core.reg 12#5).toNat % 8 = 0 := by
    rw [countBase]
    exact aligned_add _ _ (frameBase ▸ frameAlign) (by decide)
  have geometry : EntryMemory (addresses core) count (frame core) (code core) (constants core) (link core) := by
    refine ⟨⟨(by change (core.reg 10#5).toNat % 8 = 0; rw [g.context]; exact c.contextAligned), g.sourceAligned, countAlign⟩,
      contextAt.symm ▸ regionSlice_valid _ _ _ c.context_valid contextFit,
      countAt.symm ▸ regionSlice_valid _ _ _ c.stack_valid countFit, ram_region_valid _ g.sourceRAM,
      frameAt.symm ▸ regionSlice_valid _ _ _ c.stack_valid frameFit,
      textAt.symm ▸ regionSlice_valid _ _ _ c.image_valid codeFit,
      tableAt.symm ▸ regionSlice_valid _ _ _ c.image_valid tableFit, (core.reg 1#5).isLt.le, ?_, ?_⟩
    · intro p ⟨h, f⟩
      exact c.contextStack p ⟨hashIn p h, frameIn p f⟩
    · intro p read written
      have offImage (inside : image.Contains p) : False := by
        rcases written with h | f
        · exact c.contextCode p ⟨hashIn p h, inside⟩
        · exact c.stackCode p ⟨frameIn p f, inside⟩
      rcases read with bytes | n | text | table | ret
      · rcases written with h | f
        · exact g.sourceHash p ⟨bytes, contextAt ▸ h⟩
        · exact g.sourceStack p ⟨bytes, frameIn p f⟩
      · have nc : (regionSlice stack 856 8).Contains p := countAt ▸ n
        rcases written with h | f
        · exact c.contextStack p ⟨hashIn p h, regionSlice_inside _ _ _ c.stack_valid countFit p nc⟩
        · exact regionSlices_disjoint _ _ _ _ _ c.stack_valid (by decide : 0 + 752 ≤ 856) countFit p ⟨frameAt ▸ f, nc⟩
      · exact offImage (regionSlice_inside _ _ _ c.image_valid codeFit p (textAt ▸ text))
      · exact offImage (regionSlice_inside _ _ _ c.image_valid tableFit p (tableAt ▸ table))
      · exact (Nat.not_lt_of_ge ret.1) ret.2
  have write (r : Region) (valid : r.Valid) (grant : ∀ p, r.Contains p → s.mem.canWrite p 1 = true)
      (off size : Nat) (within : off + size ≤ r.bytes) :
      core.mem.canWrite (r.base + BitVec.ofNat 64 off) size = true := by
    change core.mem.allPerm (fun p => p.w && !p.x) _ _ = true
    rw [allPerm_eq_of_perm path.permissions]
    exact caller_region_write _ _ valid grant off size within
  have read (r : Region) (valid : r.Valid) (grant : ∀ p, r.Contains p → s.mem.canRead p 1 = true)
      (off size : Nat) (within : off + size ≤ r.bytes) :
      core.mem.canRead (r.base + BitVec.ofNat 64 off) size = true :=
    path.keepsRead _ _ (caller_region_read _ _ valid grant off size within)
  have even : base.toNat % 2 = 0 := by have := c.baseAligned; omega
  have native : NativeMemory core count.toNat := by
    refine ⟨g.pc.symm ▸ c.blocksCode.native path, g.pc.symm ▸ forwardEven base 608 even (by decide),
      ?_, frameAlign, ?_, ?_, ?_, ?_, ?_, ?_, g.sourceRAM, ?_, ?_, countAlign, ?_⟩
    · rw [frameBase]
      exact c.stackRAM.prefix (by decide)
    · intro j h
      rw [frameBase]
      exact read stack c.stack_valid c.stackRead j 1 (by change j + 1 ≤ 864; omega)
    · intro j h
      rw [frameBase]
      exact write stack c.stack_valid c.stackWrite j 1 (by change j + 1 ≤ 864; omega)
    · rw [← local_saved_base core, frameBase]
      exact write stack c.stack_valid c.stackWrite 640 104 (by change 744 ≤ 864; decide)
    · rw [g.context]
      refine ⟨c.contextRAM.prefix (by decide), c.contextAligned, ?_⟩
      intro i h
      exact read ctx c.context_valid c.contextRead (8 * i) 8 (by change 8 * i + 8 ≤ 200; omega)
    · intro i h
      rw [g.context]
      exact write ctx c.context_valid c.contextWrite (8 * i) 8 (by change 8 * i + 8 ≤ 200; omega)
    · rw [tableBase]
      refine ⟨c.imageRAM.offset tableFit (by decide), aligned_add _ _ c.baseAligned (by decide), ?_⟩
      intro i h
      rw [wordOffset, BitVec.add_assoc, ← show BitVec.ofNat 64 2152 = 2152#64 from rfl, ← BitVec.ofNat_add]
      exact read image c.image_valid c.imageRead _ 8 (by change 2152 + 8 * i + 8 ≤ 2792; omega)
    · intro j h
      exact path.keepsRead _ _ (g.sourceReadable j h)
    · rw [countBase]
      exact c.stackRAM.offset countFit (by decide)
    · rw [countBase]
      exact read stack c.stack_valid c.stackRead 856 8 countFit
  have table (i : Fin 80) :
      core.mem.read64 ((constants core).base + wordOffset i.val) = roundConstant i := by
    change core.mem.read64 (core.pc + 1544#64 + wordOffset i.val) = _
    rw [tableBase, ← c.table i]
    apply read64_eq_of_cells
    intro j
    apply path.keepsUnwritable
    let p := base + 2152#64 + wordOffset i.val + BitVec.ofNat 64 j.val
    have inImage : image.Contains p := by
      unfold p wordOffset
      rw [BitVec.add_assoc, BitVec.add_assoc, ← show BitVec.ofNat 64 2152 = 2152#64 from rfl,
        ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ c.image_valid _
        (by change 2152 + (8 * i.val + j.val) < 2792; have := i.isLt; have := j.isLt; omega)
    change ((s.mem.perm p).w && !(s.mem.perm p).x) = false
    cases grant : ((s.mem.perm p).w && !(s.mem.perm p).x)
    · rfl
    · rcases c.permissions.write p grant with h | h
      · exact (c.contextCode p ⟨h, inImage⟩).elim
      · exact (c.stackCode p ⟨h, inImage⟩).elim
  exact ⟨geometry, native, g.countWord, g.returnEven, table⟩

end Crypto.SHA512Update.RISCV64
