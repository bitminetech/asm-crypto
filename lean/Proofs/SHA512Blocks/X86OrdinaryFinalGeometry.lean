import Proofs.SHA512Blocks.X86OrdinaryFinalSelect

namespace Crypto.SHA512Blocks.X86_64.Caller

open X86 Crypto.Baseline
open Crypto.Reference (ByteList)
open Crypto.SHA512Block.X86_64 (hashAddress)
open Crypto.Poly1305.X86_64 (callerStack)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)

structure FinalBlockPointers (base : Val) (root core : Cpu) : Prop where
  pc : core.rip = base + 784#64
  stack : core.regs.get .rsp = root.regs.get .rsp - 336#64
  state : core.regs.get .rdi = root.regs.get .rsp - 264#64
  data : core.regs.get .rsi = root.regs.get .rsp - 192#64
  count : core.regs.get .rdx = root.regs.get .rsp - 328#64

private theorem offsetAligned {p : Val} {n : Nat} (a : p.toNat % 8 = 0) (b : n % 8 = 0) :
    (p + BitVec.ofNat 64 n).toNat % 8 = 0 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2300000 in
theorem ordinaryFinalBlockGeometry {base : Val} {s core : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) (pointers : FinalBlockPointers base s core) :
    EntryMemory (addresses core) 1#64 (frame core) (code core) (constants core) (link core) ∧
      ∀ p, (scope (addresses core) 1#64 (frame core) (code core) (constants core) (link core)).protected p →
        (callScope base s extent).protected p := by
  let m := callMemory base s extent
  let a := addresses core
  have known := caller.memory
  have stateAt : a.hashRegion = regionSlice m.frame 768 64 :=
    congrArg (fun p : Val => Region.mk p 64) (pointers.state.trans (callerFrameAddress s 264 (by decide)))
  have countAt : a.countRegion = regionSlice m.frame 704 8 :=
    congrArg (fun p : Val => Region.mk p 8) (pointers.count.trans (callerFrameAddress s 328 (by decide)))
  have dataAt : a.dataRegion 1#64 = regionSlice m.frame 840 128 :=
    congrArg (fun p : Val => Region.mk p 128) (pointers.data.trans (callerFrameAddress s 192 (by decide)))
  have textAt : code core = regionSlice m.image 784 1135 :=
    congrArg (fun p : Val => Region.mk p 1135) pointers.pc
  have tableAt : constants core = regionSlice m.image 1920 640 := by
    refine (congrArg (fun p : Val => Region.mk (p + 1136#64) 640) pointers.pc).trans ?_
    change (⟨base + 784#64 + 1136#64, 640⟩ : Region) = ⟨base + 1920#64, 640⟩
    rw [BitVec.add_assoc]
    rfl
  have scratchAt : frame core = regionSlice m.frame 0 696 := by
    unfold frame callerStack regionSlice
    rw [pointers.stack, BitVec.sub_sub, BitVec.sub_sub]
    change (⟨s.regs.get .rsp - 1032#64, 696⟩ : Region) = ⟨m.frame.base + 0#64, 696⟩
    rw [BitVec.add_zero]
    rfl
  have linkAt : link core = regionSlice m.frame 696 8 :=
    congrArg (fun p : Val => Region.mk p 8) (pointers.stack.trans (callerFrameAddress s 336 (by decide)))
  have align : m.frame.base.toNat % 8 = 0 := by
    change (s.regs.get .rsp - 1032#64).toNat % 8 = 0
    rw [BitVec.toNat_sub]
    have stack := caller.stackAlignment
    change (2^64 - 1032 + (s.regs.get .rsp).toNat) % 2^64 % 8 = 0
    omega
  have privateSpan (off size : Nat) (bound : off + size ≤ 1032) :
      (regionSlice m.frame off size).Valid ∧ ∀ p, (regionSlice m.frame off size).Contains p → m.frame.Contains p :=
    ⟨regionSlice_valid _ _ _ known.frameValid bound, regionSlice_inside _ _ _ known.frameValid bound⟩
  have publicSpan (off size : Nat) (bound : off + size ≤ 2624) :
      (regionSlice m.image off size).Valid ∧ ∀ p, (regionSlice m.image off size).Contains p → m.image.Contains p :=
    ⟨regionSlice_valid _ _ _ known.imageValid bound, regionSlice_inside _ _ _ known.imageValid bound⟩
  have st := privateSpan 768 64 (by decide)
  have ct := privateSpan 704 8 (by decide)
  have payload := privateSpan 840 128 (by decide)
  have space := privateSpan 0 696 (by decide)
  have ret := privateSpan 696 8 (by decide)
  have instr := publicSpan 784 1135 (by decide)
  have k := publicSpan 1920 640 (by decide)
  constructor
  swap
  · intro p member
    change (_ ∨ _ ∨ _ ∨ _ ∨ _) ∨ (_ ∨ _) at member
    rcases member with (data | count | text | table | returnSlot) | (state | scratch)
    · exact .inr (.inr (payload.2 p (dataAt ▸ data)))
    · exact .inr (.inr (ct.2 p (countAt ▸ count)))
    · exact .inl (.inl (.inr (instr.2 p (textAt ▸ text))))
    · exact .inl (.inl (.inr (k.2 p (tableAt ▸ table))))
    · exact .inr (.inr (ret.2 p (linkAt ▸ returnSlot)))
    · exact .inr (.inr (st.2 p (stateAt ▸ state)))
    · exact .inr (.inr (space.2 p (scratchAt ▸ scratch)))
  refine ⟨⟨?_, ?_, ?_⟩, stateAt.symm ▸ st.1, countAt.symm ▸ ct.1, dataAt.symm ▸ payload.1,
    scratchAt.symm ▸ space.1, textAt.symm ▸ instr.1, tableAt.symm ▸ k.1, linkAt.symm ▸ ret.1, ?_, ?_⟩
  · change (core.regs.get .rdi).toNat % 8 = 0
    rw [pointers.state, callerFrameAddress s 264 (by decide)]
    exact offsetAligned align (by decide)
  · change (core.regs.get .rsi).toNat % 8 = 0
    rw [pointers.data, callerFrameAddress s 192 (by decide)]
    exact offsetAligned align (by decide)
  · change (core.regs.get .rdx).toNat % 8 = 0
    rw [pointers.count, callerFrameAddress s 328 (by decide)]
    exact offsetAligned align (by decide)
  · intro p clash
    exact regionSlices_disjoint m.frame 0 696 768 64 known.frameValid (by decide) (by change 768 + 64 ≤ 1032; decide) p
      ⟨scratchAt ▸ clash.2, stateAt ▸ clash.1⟩
  · intro p read written
    have inFrame : m.frame.Contains p := by
      rcases written with h | f
      · exact st.2 p (stateAt ▸ h)
      · exact space.2 p (scratchAt ▸ f)
    have disjoint (off size : Nat) (frameGap : 696 ≤ off) (hashGap : off + size ≤ 768) (fits : off + size ≤ 1032)
        (away : (regionSlice m.frame off size).Contains p) : False := by
      rcases written with h | f
      · exact regionSlices_disjoint m.frame off size 768 64 known.frameValid hashGap (by change 768 + 64 ≤ 1032; decide) p ⟨away, stateAt ▸ h⟩
      · exact regionSlices_disjoint m.frame 0 696 off size known.frameValid (by omega) fits p ⟨scratchAt ▸ f, away⟩
    rcases read with data | count | text | table | saved
    · rcases written with h | f
      · exact regionSlices_disjoint m.frame 768 64 840 128 known.frameValid (by decide) (by change 840 + 128 ≤ 1032; decide) p
          ⟨stateAt ▸ h, dataAt ▸ data⟩
      · exact regionSlices_disjoint m.frame 0 696 840 128 known.frameValid (by decide) (by change 840 + 128 ≤ 1032; decide) p
          ⟨scratchAt ▸ f, dataAt ▸ data⟩
    · exact disjoint 704 8 (by decide) (by decide) (by decide) (countAt ▸ count)
    · exact known.frameImage p ⟨inFrame, instr.2 p (textAt ▸ text)⟩
    · exact known.frameImage p ⟨inFrame, k.2 p (tableAt ▸ table)⟩
    · exact disjoint 696 8 (by decide) (by decide) (by decide) (linkAt ▸ saved)

end Crypto.SHA512Blocks.X86_64.Caller
