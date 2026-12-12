import Proofs.Ed25519Hash.RISCV64Streaming
import Proofs.SHA512Final.RISCV64MatchedResult

namespace Crypto.Ed25519.Hash.RISCV64

open Crypto.Baseline (Region BorrowScope)
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort (RAMWindow)
open Crypto.BlsFpSqrt.ARM64.Restricted (view restrictMem restricted_scope restricted_read restricted_write
  restricted_exec restricted_read64 restricted_read8)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace CallerText observePolyCode forwardEven)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlice_subset
  regionSlices_disjoint disjoint_subsets)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions allPerm_eq_of_perm)
open Crypto.Poly1305.RISCV64 (execute reservedStack)
open Crypto.SHA512Final.RISCV64
open Crypto.SHA512Update.ARM64 (readInput read_chain_word)
open Crypto.SHA512CallerRebindImage.RISCV64 (final)
open Crypto.SHA512Block.RISCV64 (wordOffset)
open Crypto.Keccak256 (byteLength)
open Crypto.Reference.SHA512Final (Input)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_read caller_region_write allPerm_true_iff)

def finalBase (base : Addr) := shaBase base + 464#64

structure ClosingCall (base : Addr) extends StreamingCall base where
  finalText : CallerText final (finalBase base) (byteLength final + 2) cpu
  outputRAM : RAMWindow (cpu.reg 13#5) 64
  outputWrite : ∀ p, (digestRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  outputFrame : (digestRegion cpu).Disjoint (fullFrame cpu)
  outputImage : (digestRegion cpu).Disjoint (shaRegion base)
  returnEven : (cpu.reg 1#5).toNat % 2 = 0

def finalArg (s : CPU) : CPU := execute (HashChild.phase .final).program s

noncomputable def finalView (base : Addr) (s : CPU) : CPU := view (scope (finalBase base) s) s

structure FinalReady {base : Addr} (c : ClosingCall base) (s : CPU) (streamTrace : List (List Access)) where
  events : List (List Access)
  path : BorrowedSailTrace c.scope.protected c.cpu events (finalArg s)
  sp : (finalArg s).reg 2#5 = frameBase c.cpu
  ctx : (finalArg s).reg 10#5 = frameBase c.cpu
  output : (finalArg s).reg 11#5 = c.cpu.reg 13#5
  link : (finalArg s).reg 1#5 = base + 94#64
  pc : (finalArg s).pc = finalBase base
  saved : OuterSaved c.cpu (finalArg s)
  input : readInput (finalArg s).mem ((finalArg s).reg 10#5) = c.fullInput

  observed : events = streamTrace ++ observePolyCode (HashChild.phase .final).program s

theorem finalReady {base : Addr} (c : ClosingCall base) {s : CPU} {events}
    (stream : Streamed c.toStreamingCall s events) (rights : ScopedPermissions c.scope c.cpu.mem) :
    Nonempty (FinalReady c s events) := by
  obtain ⟨edge, tail⟩ := linkedHandoff (base := base) .final (c.text.keep stream.path) stream.pc
    (rights.preserved stream.path.permissions)
  have stack : (finalArg s).reg 2#5 = frameBase c.cpu :=
    (edge.saved 2#5 (by decide) (by decide) (by decide)).trans stream.sp
  have ctx : (finalArg s).reg 10#5 = frameBase c.cpu := edge.context.trans stream.sp
  have memory : (finalArg s).mem = s.mem := edge.memory
  refine ⟨⟨_, stream.path.append tail, stack, ctx, edge.argument.trans stream.output, edge.link, ?_, ?_, ?_, rfl⟩⟩
  · exact edge.pc.trans (by rw [finalBase, shaBase, BitVec.add_assoc]; rfl)
  · intro p hit
    rw [memory]
    exact stream.saved p hit
  · rw [memory, ctx]
    exact stream.state

private theorem finalCodeSubset {base : Addr} (c : ClosingCall base) (p : Addr)
    (h : (imageRegion (finalBase base)).Contains p) : (shaRegion base).Contains p :=
  regionSlice_inside (shaRegion base) 464 2504 c.shaRAM.noWrap
    (by change 464 + 2504 ≤ 3032; decide) p h

set_option maxRecDepth 32768 in
private theorem finalUpdateSubset {base : Addr} (c : ClosingCall base) (p : Addr)
    (h : (imageRegion (finalBase base)).Contains p) :
    (Crypto.SHA512Update.RISCV64.codeRegion (updateBase base)).Contains p := by
  have same : imageRegion (finalBase base) = regionSlice
      (Crypto.SHA512Update.RISCV64.codeRegion (updateBase base)) 288 2504 := by
    simp only [imageRegion, finalBase, regionSlice, Crypto.SHA512Update.RISCV64.codeRegion, updateBase,
      BitVec.add_assoc]
    rfl
  rw [same] at h
  have valid : (Crypto.SHA512Update.RISCV64.codeRegion (updateBase base)).Valid :=
    c.updateLink.text.ram.noWrap
  exact regionSlice_inside (Crypto.SHA512Update.RISCV64.codeRegion (updateBase base)) 288 2504 valid
    (by change 288 + 2504 ≤ 2792; decide) p h

private theorem finalCodeView {base : Addr} {s : CPU} {address : Addr} {extent : Nat}
    {image : List (Array UInt8)} (text : CallerText image address extent s)
    (within : ∀ j < extent, (imageRegion (finalBase base)).Contains (address + BitVec.ofNat 64 j)) :
    CallerText image address extent (finalView base s) := by
  have held (j : Nat) (fit : j < extent) : (scope (finalBase base) s).protected (address + BitVec.ofNat 64 j) :=
    .inl (within j fit)
  refine ⟨?_, text.ram, (restricted_exec held).trans text.exec, text.length⟩
  intro j hj
  change UInt8.ofBitVec ((restrictMem _ s.mem).read8 _) = _
  rw [restricted_read8]
  exact text.loaded j hj

private theorem wordRead (memory : Arm64.Memory) (sc : BorrowScope) {p : Addr} (h : sc.protected p) :
    (restrictMem sc memory).canRead p 1 = memory.canRead p 1 :=
  restricted_read (fun i hi => by
    have zero : i = 0 := by omega
    simpa [zero] using h)

private theorem wordWrite (memory : Arm64.Memory) (sc : BorrowScope) {p : Addr} (h : sc.exclusive p) :
    (restrictMem sc memory).canWrite p 1 = memory.canWrite p 1 :=
  restricted_write (fun i hi => by
    have zero : i = 0 := by omega
    simpa [zero] using h)

private theorem localWrite (original : CPU) (sc : BorrowScope) (physical : Arm64.Memory)
    (same : ∀ x, original.mem.perm x = physical.perm x) (reg : Region)
    (owned : ∀ p, reg.Contains p → sc.exclusive p)
    (granted : ∀ p, reg.Contains p → physical.canWrite p 1 = true) :
    ∀ p, reg.Contains p → (view sc original).mem.canWrite p 1 = true := by
  intro p hit
  change (restrictMem sc original.mem).canWrite p 1 = true
  rw [wordWrite original.mem sc (owned p hit)]
  change original.mem.allPerm (fun flags => flags.w && !flags.x) p 1 = true
  exact (allPerm_eq_of_perm same _ _ _).trans (granted p hit)

private theorem localRead (original : CPU) (sc : BorrowScope) (physical : Arm64.Memory)
    (keeps : ∀ p, physical.canRead p 1 = true → original.mem.canRead p 1 = true) (reg : Region)
    (owned : ∀ p, reg.Contains p → sc.protected p)
    (granted : ∀ p, reg.Contains p → physical.canRead p 1 = true) :
    ∀ p, reg.Contains p → (view sc original).mem.canRead p 1 = true := by
  intro p hit
  change (restrictMem sc original.mem).canRead p 1 = true
  rw [wordRead original.mem sc (owned p hit)]
  exact keeps p (granted p hit)

structure FinalGeometry {base : Addr} (c : ClosingCall base) (s : CPU) : Prop where
  context : context (finalView base s) = contextFrame c.cpu
  stack : stackRegion (finalView base s) = childFrame c.cpu
  out : digest (finalView base s) = digestRegion c.cpu

theorem FinalReady.geo {base : Addr} {c : ClosingCall base} {s : CPU} {streamTrace} (r : FinalReady c s streamTrace) :
    FinalGeometry c (finalArg s) := by
  refine ⟨?_, ?_, ?_⟩
  · change Crypto.SHA512Update.RISCV64.contextRegion (finalArg s) = _
    exact contextMem r.ctx
  · change Crypto.SHA512Update.RISCV64.stackRegion (finalArg s) = _
    exact stackMem r.sp
  · change Region.mk ((finalArg s).reg 11#5) 64 = _
    rw [r.output]
    rfl

theorem FinalReady.subset {base : Addr} {c : ClosingCall base} {s : CPU} {streamTrace} (r : FinalReady c s streamTrace)
    (p : Addr) (used : (scope (finalBase base) (finalArg s)).protected p) :
    c.scope.protected p := by
  have valid : (fullFrame c.cpu).Valid := c.updateLink.frameRAM.noWrap
  rcases used with code | ctx | digest | stack
  · exact .inl (.inr (.inr (.inr (.inr (finalCodeSubset c p code)))))
  · change (context (finalView base (finalArg s))).Contains p at ctx
    rw [r.geo.context] at ctx
    exact .inr (.inl (regionSlice_inside _ 864 200 valid (by change 864 + 200 ≤ 1280; decide) p ctx))
  · change (Crypto.SHA512Final.RISCV64.digest (finalView base (finalArg s))).Contains p at digest
    rw [r.geo.out] at digest
    exact .inr (.inr digest)
  · change (stackRegion (finalView base (finalArg s))).Contains p at stack
    rw [r.geo.stack] at stack
    exact .inr (.inl (regionSlice_inside _ 0 864 valid (by change 0 + 864 ≤ 1280; decide) p stack))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency true in
private theorem admitView {base : Addr} (c : ClosingCall base) (original : CPU)
    {events} (path : BorrowedSailTrace c.scope.protected c.cpu events original)
    (geo : FinalGeometry c original)
    (sp : original.reg 2#5 = frameBase c.cpu) (ctx : original.reg 10#5 = frameBase c.cpu)
    (output : original.reg 11#5 = c.cpu.reg 13#5) (pc : original.pc = finalBase base)
    (input : readInput original.mem (original.reg 10#5) = c.fullInput) :
    DigestEntry (finalBase base) (finalView base original) c.fullInput := by
  let v := finalView base original
  let sc := scope (finalBase base) original
  have mem : v.mem = restrictMem sc original.mem := rfl
  have state := geo.context
  have stack := geo.stack
  have digestAt := geo.out
  have rwFrame := c.updateLink
  have valid : (fullFrame c.cpu).Valid := rwFrame.frameRAM.noWrap
  have ramState : RAMWindow (context v).base 200 := by
    rw [state]
    exact rwFrame.frameRAM.offset (k := 864) (by decide) (by decide)
  have ramStack : RAMWindow (stackRegion v).base 864 := by
    rw [stack]
    simpa [childFrame, regionSlice] using rwFrame.frameRAM.prefix (by decide : 864 ≤ 1280)
  have stateValid : (context v).Valid := ramState.noWrap
  have stackValid : (stackRegion v).Valid := ramStack.noWrap
  have imageRAM : RAMWindow (finalBase base) 2504 := c.shaRAM.offset (k := 464) (by decide) (by decide)
  have imgValid : (imageRegion (finalBase base)).Valid := imageRAM.noWrap
  have stateIn p (hit : (context v).Contains p) : (fullFrame c.cpu).Contains p := by
    rw [state] at hit
    exact regionSlice_inside _ 864 200 valid (by change 864 + 200 ≤ 1280; decide) p hit
  have stackIn p (hit : (stackRegion v).Contains p) : (fullFrame c.cpu).Contains p := by
    rw [stack] at hit
    exact regionSlice_inside _ 0 864 valid (by change 0 + 864 ≤ 1280; decide) p hit
  have writeState := localWrite original sc c.cpu.mem path.permissions (context v)
    (fun _ h => .inl h) (fun p h => rwFrame.frameWrite p (stateIn p h))
  have writeStack := localWrite original sc c.cpu.mem path.permissions (stackRegion v)
    (fun _ h => .inr (.inr h)) (fun p h => rwFrame.frameWrite p (stackIn p h))
  have readState := localRead original sc c.cpu.mem (fun p => path.keepsRead p 1) (context v)
    (fun _ h => .inr (.inl h)) (fun p h => rwFrame.frameRead p (stateIn p h))
  have readStack := localRead original sc c.cpu.mem (fun p => path.keepsRead p 1) (stackRegion v)
    (fun _ h => .inr (.inr (.inr h))) (fun p h => rwFrame.frameRead p (stackIn p h))
  have writeDigest := localWrite original sc c.cpu.mem path.permissions (digest v)
    (fun _ h => .inr (.inl h)) (fun p h => c.outputWrite p (digestAt ▸ h))
  have alignedStack : (v.reg 2#5).toNat % 16 = 0 := sp ▸ frameAligned c.cpu rwFrame.stackAligned
  have alignedContext : (v.reg 10#5).toNat % 8 = 0 := by
    change (original.reg 10#5).toNat % 8 = 0
    rw [ctx, ← sp]
    exact (by change (v.reg 2#5).toNat % 8 = 0; omega)
  have alignedBase : (finalBase base).toNat % 8 = 0 := by
    have same : finalBase base = updateBase base + 288#64 := by rw [finalBase, updateBase, BitVec.add_assoc]; rfl
    rw [same]
    exact Crypto.Poly1305.RISCV64.aligned_add _ _ rwFrame.text.aligned (by decide)
  have text : CallerText final (finalBase base) (byteLength final + 2) v := by
    apply finalCodeView (c.finalText.native path)
    intro j fit
    exact caller_region_contains_offset _ imgValid j (by
      have size : byteLength final + 2 ≤ 2504 := by decide +kernel
      change j < 2504
      omega)
  have codeBlocks : CallerText Crypto.SHA512Blocks.Image.RISCV64 (finalBase base + 320#64) 1540 v := by
    have held := (rwFrame.text.keep path rwFrame.imageFixed).blocks
    have same : updateBase base + 608#64 = finalBase base + 320#64 := by
      rw [updateBase, finalBase, BitVec.add_assoc, BitVec.add_assoc]; rfl
    apply finalCodeView (same ▸ held)
    intro j fit
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 320 = 320#64 from rfl, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ imgValid _ (by change 320 + j < 2504; omega)
  have stackWriteRange (off n : Nat) (fit : off + n ≤ 864) :=
    caller_region_write v.mem (stackRegion v) stackValid writeStack off n (by exact fit)
  have stateWriteRange (off n : Nat) (fit : off + n ≤ 200) :=
    caller_region_write v.mem (context v) stateValid writeState off n (by exact fit)
  have stateReadRange (off n : Nat) (fit : off + n ≤ 200) :=
    caller_region_read v.mem (context v) stateValid readState off n (by exact fit)
  have saveAddr : reservedStack v 0 = (stackRegion v).base + BitVec.ofNat 64 752 := by
    change v.reg 2#5 - 112#64 = v.reg 2#5 - 864#64 + 752#64
    bv_omega
  have countAddr : v.reg 2#5 - 112#64 + 104#64 = (stackRegion v).base + BitVec.ofNat 64 856 := by
    change v.reg 2#5 - 112#64 + 104#64 = v.reg 2#5 - 864#64 + 856#64
    bv_omega
  let offset := 72 + c.fullInput.count.toNat % 128
  have markAddr : marker v c.fullInput = (context v).base + BitVec.ofNat 64 offset := by
    rw [marker, byteCountMask, BitVec.add_assoc, BitVec.ofNat_add]
    rfl
  have markFit : offset + 1 ≤ 200 := by
    have h := Nat.mod_lt c.fullInput.count.toNat (show 0 < 128 by decide)
    dsimp only [offset]
    omega
  have safeStack : (context v).Disjoint (stackRegion v) := by
    rw [state, stack]
    intro p hits
    exact regionSlices_disjoint _ 0 864 864 200 valid (by decide)
      (by change 864 + 200 ≤ 1280; decide) p ⟨hits.2, hits.1⟩
  have saveRAM : RAMWindow (reservedStack v 0) 112 :=
    saveAddr.symm ▸ ramStack.offset (k := 752) (by decide) (by decide)
  have caller : Entry (finalBase base) v c.fullInput := by
    refine ⟨pc, by omega, alignedStack, ?_, saveRAM, ⟨text⟩, ?_⟩
    · rw [saveAddr]
      exact stackWriteRange 752 112 (by decide)
    · exact (restricted_read64 _ _ _).trans (congrArg (·.count) input)
  have marking : MarkerEntry (finalBase base) v c.fullInput := by
    refine ⟨caller, stateValid, saveRAM.noWrap, ?_, alignedContext, stateReadRange 64 8 (by decide),
      ramState.offset (k := 64) (by decide) (by decide), ?_, ?_⟩
    · intro p hits
      apply safeStack p
      refine ⟨hits.1, ?_⟩
      exact regionSlice_inside _ 752 112 stackValid (by change 752 + 112 ≤ 864; decide) p (by
        simpa only [regionSlice, saveRegion, saveAddr] using hits.2)
    · rw [markAddr]; exact stateWriteRange offset 1 markFit
    · rw [markAddr]; exact ramState.offset markFit (by decide)
  have geometry : Geometry (finalBase base) v c.fullInput :=
    ⟨⟨marking, ramState.offset (k := 72) (by decide) (by decide), stateWriteRange 72 128 (by decide)⟩,
      imgValid, stackValid, safeStack,
      disjoint_subsets rwFrame.frameImage stateIn (finalUpdateSubset c),
      disjoint_subsets rwFrame.frameImage stackIn (finalUpdateSubset c)⟩
  have dispatch : DispatchEntry (finalBase base) v c.fullInput :=
    ⟨geometry, countAddr.symm ▸ stackWriteRange 856 8 (by decide),
      countAddr.symm ▸ ramStack.offset (k := 856) (by decide) (by decide)⟩
  have borrow : BorrowEntry (finalBase base) v c.fullInput := by
    refine ⟨dispatch, ramStack, ramState, imageRAM, codeBlocks, readStack, writeStack, readState, writeState,
      ?_, ?_, alignedBase, ?_⟩
    · intro p h
      exact (wordRead original.mem sc (.inl h)).trans (path.keepsRead _ _ (rwFrame.imageRead _ (finalUpdateSubset c _ h)))
    · intro p h
      have outside : ¬sc.exclusive p := by
        rintro (ctx | out | sp)
        · exact geometry.stateImage p ⟨ctx, h⟩
        · exact c.outputImage p ⟨digestAt ▸ out, finalCodeSubset c _ h⟩
        · exact geometry.stackImage p ⟨sp, h⟩
      cases h : ((v.mem.perm p).w && !(v.mem.perm p).x)
      · rfl
      · exact (outside ((restricted_scope sc original.mem).write p h)).elim
    · intro i
      have same : finalBase base + 1864#64 + wordOffset i.val =
          updateBase base + 2152#64 + wordOffset i.val := by
        rw [updateBase, finalBase]
        rw [BitVec.add_assoc (shaBase base) 464#64 1864#64,
          BitVec.add_assoc (shaBase base) 176#64 2152#64]
        rfl
      rw [same]
      exact (restricted_read64 _ _ _).trans ((rwFrame.text.keep path rwFrame.imageFixed).table i)
  have outValid : (digest v).Valid := by
    rw [digestAt]
    exact c.outputRAM.noWrap
  exact ⟨borrow, outValid,
    disjoint_subsets c.outputFrame (fun _ h => digestAt ▸ h) stateIn,
    disjoint_subsets c.outputFrame (fun _ h => digestAt ▸ h) stackIn,
    disjoint_subsets c.outputImage (fun _ h => digestAt ▸ h) (finalCodeSubset c),
    (by change RAMWindow (original.reg 11#5) 64; rw [output]; exact c.outputRAM), writeDigest⟩

theorem FinalReady.admit {base : Addr} {c : ClosingCall base} {s : CPU} {streamTrace} (r : FinalReady c s streamTrace) :
    DigestEntry (finalBase base) (finalView base (finalArg s)) c.fullInput :=
  admitView c (finalArg s) r.path r.geo r.sp r.ctx r.output r.pc r.input

end Crypto.Ed25519.Hash.RISCV64
