import Proofs.SHA512Blocks.X86OrdinaryLinkedReplay

namespace Crypto.SHA512Blocks.X86_64.Caller

open X86 Crypto.Baseline
open Crypto.Reference (ByteList)
open Crypto.SHA512Block.X86_64 (hashAddress blockImage BlockReplay decodeChunk)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside)
open Crypto.X86_64 (Event)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

structure AuthorityFlows (child parent : Authority) : Prop where
  read : ∀ p, child.readable p → parent.readable p
  write : ∀ p, child.writable p → parent.writable p
  execute : ∀ p, child.executable p → parent.executable p

theorem AuthorityFlows.grants {child parent : Authority} (flows : AuthorityFlows child parent)
    {s : Cpu} {i : Instr} {es} (grant : PermittedAccesses child s i es) :
    PermittedAccesses parent s i es := by
  refine ⟨fun p atCode => ⟨(grant.1 p atCode).1, flows.execute p (grant.1 p atCode).2⟩, ?_⟩
  intro a member p slot
  have ok := grant.2 a member p slot
  refine ⟨ok.1, ?_⟩
  cases writes : a.write
  · exact flows.read p (by simpa only [writes, Bool.false_eq_true, if_false] using ok.2)
  · exact flows.write p (by simpa only [writes, if_true] using ok.2)

private theorem linked_widen {base : Val} {child parent : Authority} {s t : Cpu} {events : List Event}
    (path : LinkedReplay base child s events t) (flows : AuthorityFlows child parent) :
    LinkedReplay base parent s events t := by
  induction path with
  | nil => exact .nil _
  | step routine fetch form grant tail ih => exact .step routine fetch form (flows.grants grant) ih

structure OuterCoreGeometry (base : Val) (s core : Cpu) (m : ByteList) (extent : Nat) (n : Val) : Prop where
  stack : ∀ p, (frame core).Contains p → (callMemory base s extent).frame.Contains p
  chain : ∀ p, (addresses core).hashRegion.Contains p → (callMemory base s extent).frame.Contains p
  count : ∀ p, (addresses core).countRegion.Contains p → (callMemory base s extent).frame.Contains p
  link : ∀ p, (Crypto.SHA512Blocks.X86_64.link core).Contains p → (callMemory base s extent).frame.Contains p
  table : ∀ p, (constants core).Contains p → (callMemory base s extent).image.Contains p
  code : ∀ p, (Crypto.SHA512Blocks.X86_64.code core).Contains p → (callMemory base s extent).image.Contains p
  data : ∀ p, ((addresses core).dataRegion n).Contains p →
    ((callMemory base s extent).payload m).Contains p ∨ (callMemory base s extent).frame.Contains p

theorem outerCoreAuthority {base : Val} {s core : Cpu} {m : ByteList} {extent : Nat} {n : Val}
    (scope : OuterCoreGeometry base s core m extent n) :
    AuthorityFlows (authority core (snapshot core n)) (logicalAuthority base s m extent) := by
  refine ⟨?_, ?_, scope.code⟩
  · intro p member
    change (_ ∨ _ ∨ _ ∨ _ ∨ _) ∨ (_ ∨ _) at member
    rcases member with (payload | count | text | table | ret) | (digest | scratch)
    · rcases scope.data p payload with input | within
      · exact .inl (.inr (.inl input))
      · exact .inl (.inr (.inr (.inl within)))
    · exact .inl (.inr (.inr (.inl (scope.count p count))))
    · exact .inl (.inr (.inr (.inr (scope.code p text))))
    · exact .inl (.inr (.inr (.inr (scope.table p table))))
    · exact .inl (.inr (.inr (.inl (scope.link p ret))))
    · exact .inl (.inr (.inr (.inl (scope.chain p digest))))
    · exact .inl (.inr (.inr (.inl (scope.stack p scratch))))
  · intro p member
    rcases member with digest | scratch
    · exact .inr (scope.chain p digest)
    · exact .inr (scope.stack p scratch)

structure OuterCorePointers (base : Val) (s core : Cpu) : Prop where
  pc : core.rip = base + 784#64
  stack : core.regs.get .rsp = s.regs.get .rsp - 336#64
  chain : core.regs.get .rdi = s.regs.get .rsp - 264#64
  count : core.regs.get .rdx = s.regs.get .rsp - 328#64

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem outerCoreGeometry {base : Val} {s core : Cpu} {m : ByteList} {extent : Nat} {auth : Authority} {n : Val}
    (caller : CallerEntry base s m extent auth) (ptrs : OuterCorePointers base s core)
    (data : ∀ p, ((addresses core).dataRegion n).Contains p →
      ((callMemory base s extent).payload m).Contains p ∨ (callMemory base s extent).frame.Contains p) :
    OuterCoreGeometry base s core m extent n := by
  let root := callMemory base s extent
  have span (off len : Nat) (fit : off + len ≤ 1032) (p : Val)
      (inside : (regionSlice root.frame off len).Contains p) : root.frame.Contains p :=
    regionSlice_inside _ _ _ caller.memory.frameValid fit p inside
  have image (off len : Nat) (fits : off + len ≤ 2624) (p : Val)
      (inside : (regionSlice root.image off len).Contains p) : root.image.Contains p :=
    regionSlice_inside _ _ _ caller.memory.imageValid fits p inside
  have stack : frame core = regionSlice root.frame 0 696 := by
    unfold frame Crypto.Poly1305.X86_64.callerStack regionSlice
    rw [ptrs.stack, BitVec.sub_sub, BitVec.sub_sub]
    change (⟨s.regs.get .rsp - 1032#64, 696⟩ : Region) = ⟨root.frame.base + 0#64, 696⟩
    rw [BitVec.add_zero]
    rfl
  have chain : (addresses core).hashRegion = regionSlice root.frame 768 64 :=
    congrArg (fun p : Val => Region.mk p 64) (ptrs.chain.trans (callerFrameAddress s 264 (by decide)))
  have count : (addresses core).countRegion = regionSlice root.frame 704 8 :=
    congrArg (fun p : Val => Region.mk p 8) (ptrs.count.trans (callerFrameAddress s 328 (by decide)))
  have link : Crypto.SHA512Blocks.X86_64.link core = regionSlice root.frame 696 8 :=
    congrArg (fun p : Val => Region.mk p 8) (ptrs.stack.trans (callerFrameAddress s 336 (by decide)))
  have code : Crypto.SHA512Blocks.X86_64.code core = regionSlice root.image 784 1135 := by
    unfold Crypto.SHA512Blocks.X86_64.code regionSlice
    rw [ptrs.pc]
    rfl
  have table : constants core = regionSlice root.image 1920 640 := by
    unfold constants regionSlice
    rw [ptrs.pc, BitVec.add_assoc]
    rfl
  exact ⟨fun p h => span 0 696 (by decide) p (stack ▸ h),
    fun p h => span 768 64 (by decide) p (chain ▸ h),
    fun p h => span 704 8 (by decide) p (count ▸ h),
    fun p h => span 696 8 (by decide) p (link ▸ h),
    fun p h => image 1920 640 (by decide) p (table ▸ h),
    fun p h => image 784 1135 (by decide) p (code ▸ h), data⟩

theorem updateCoreAuthority {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) (nonempty : blockCount (updateEntry s) ≠ 0#64) :
    let core := compressorEntry (updateEntry s)
    AuthorityFlows (authority core (snapshot core (blockCount (updateEntry s)))) (logicalAuthority base s m extent) := by
  let core := compressorEntry (updateEntry s)
  let n := blockCount (updateEntry s)
  let root := callMemory base s extent
  have native := ordinaryBlockDispatch caller nonempty
  have dataAt : (addresses core).dataRegion n = regionSlice (root.payload m) 0 (128 * n.toNat) := by
    unfold Addresses.dataRegion addresses regionSlice
    rw [show core.regs.get .rsi = _ from native.payload]
    change (⟨s.regs.get .rdi + BitVec.ofNat 64 m.offset, 128 * n.toNat⟩ : Region) =
      ⟨(root.payload m).base + 0#64, 128 * n.toNat⟩
    rw [BitVec.add_zero]
    rfl
  have fits : 0 + 128 * n.toNat ≤ (root.payload m).bytes := by
    rw [show n.toNat = _ from logicalCountSize caller, Nat.zero_add, Nat.mul_comm]
    exact Nat.div_mul_le_self _ _
  exact outerCoreAuthority (outerCoreGeometry caller ⟨native.pc, native.stack, native.context, native.countPointer⟩
    (fun p input => .inl (regionSlice_inside _ 0 _ caller.memory.payload_valid fits p (dataAt ▸ input))))

theorem finalCoreAuthority {base : Val} {s core : Cpu} {m : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s m extent auth) (ptrs : FinalBlockPointers base s core) :
    AuthorityFlows (authority core (snapshot core 1#64)) (logicalAuthority base s m extent) := by
  have dataAt : (addresses core).dataRegion 1#64 = regionSlice (callMemory base s extent).frame 840 128 :=
    congrArg (fun p : Val => Region.mk p 128) (ptrs.data.trans (callerFrameAddress s 192 (by decide)))
  exact outerCoreAuthority (outerCoreGeometry caller ⟨ptrs.pc, ptrs.stack, ptrs.state, ptrs.count⟩
    (fun p payload => .inr (regionSlice_inside _ 840 128 caller.memory.frameValid
      (by change 840 + 128 ≤ 1032; decide) p (dataAt ▸ payload))))

theorem linkedCompressor {base : Val} {core out : Cpu} {n : Val} {auth : Authority} {ops : List Instr}
    {events : List Event} (path : BlockReplay core.rip (authority core (snapshot core n)) core ops events out)
    (address : core.rip = base + 784#64) (flows : AuthorityFlows (authority core (snapshot core n)) auth) :
    LinkedReplay base auth core events out :=
  linked_widen (LinkedReplay.fromScalar (routine := .blocks) (fun _ => congrArg (fun p =>
    Crypto.X86_64.FieldReplay.fetch decodeChunk blockImage p _) address) path) flows

end Crypto.SHA512Blocks.X86_64.Caller
