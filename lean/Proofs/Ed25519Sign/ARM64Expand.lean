import Proofs.Ed25519Sign.ARM64HashMemory
import Proofs.Ed25519Expand.ARM64Equal

namespace Crypto.Ed25519.Sign.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256 (regionSlice stackRegion stackRegion_slice stackRegion_valid regionSlice_valid
  regionSlice_inside regionSlices_disjoint disjoint_subsets)
open Crypto.Reference.SHA512Block (Word)

namespace Expander

open Crypto.Ed25519.Expand.ARM64 (Invocation expandProgram)
open Crypto.Ed25519.Hash.ARM64 (LinkProfile)

def linkProfile : LinkProfile → Crypto.Ed25519.Expand.ARM64.LinkProfile
  | .unix => .unix
  | .windowsBaseline => .windowsBaseline
  | .windowsSha => .windowsSha

theorem sha_address (profile : LinkProfile) (base : Word) :
    Crypto.Ed25519.Expand.ARM64.shaBase (linkProfile profile) (base + 720#64) =
      Crypto.Ed25519.Hash.ARM64.shaBase profile (base + 880#64) := by
  cases profile <;>
    change base + _ + _ = base + _ + _ <;>
    simp only [BitVec.add_assoc] <;> rfl

theorem setup (base : Word) (before entry : State)
    (pc : before.pc = base + 32#64)
    (projection : CPUProjection entry = CPUProjection (childEntry .expand before)) :
    entry.pc = base + 720#64 ∧ entry.sp = before.sp ∧ entry.status = before.status ∧
    entry.readReg64 .x0 = before.readReg64 .x0 ∧ entry.readReg64 .x1 = before.sp := by
  have pcEq := congrArg State.pc projection
  have spEq := congrArg State.sp projection
  have statusEq := congrArg State.status projection
  have reg (r : Reg) : entry.readReg64 r = (childEntry .expand before).readReg64 r := by
    simpa only [projection_read64] using congrArg (fun st : State => st.readReg64 r) projection
  simp only [projection_pc, projection_sp, projection_status] at pcEq spEq statusEq
  simp (config := {decide := true}) [childEntry, callDelta, stageSite, stageSetup, stageStart,
    stageTarget, runDecoded, Crypto.Ed25519.PublicKey.ARM64.linkedBranch,
    execInstWithSvc, execLogicalShift, evalLogical, shiftVal, shift64, evalAddSub,
    State.readReg64, State.readReg, State.writeReg64, State.writeReg, State.advancePC, State.setPC,
    RegFile.read, RegFile.write, addWithCarry64_add, pc, BitVec.add_assoc,
    Crypto.Ed25519.Sign.ARM64.add, Crypto.Ed25519.Sign.ARM64.copy] at pcEq spEq statusEq ⊢
  refine ⟨pcEq, spEq, statusEq, ?_, ?_⟩
  · exact reg .x0
  · change entry.readReg64 .x1 = before.sp
    refine (reg .x1).trans ?_
    have args := (stage_arguments .expand before).1
    have output := congrArg (fun x => x.2.1) args
    exact output

theorem regions (profile : LinkProfile) (base root : Word) (before entry : State)
    (pc : before.pc = base + 32#64) (sp : before.sp = root - 576#64)
    (projection : CPUProjection entry = CPUProjection (childEntry .expand before)) :
    let m := Crypto.Ed25519.Expand.ARM64.memory (linkProfile profile) (base + 720#64) entry
    m.frame = regionSlice (localFrame root) 0 1216 ∧
    m.output = regionSlice (localFrame root) 1216 64 ∧
    m.seed = ⟨before.readReg64 .x0, 32⟩ := by
  obtain ⟨_, childSP, _, seed, output⟩ := setup base before entry pc projection
  refine ⟨?_, ?_, ?_⟩
  · change stackRegion entry.sp 1216 = _
    rw [childSP, sp, localFrame, stackRegion_slice _ _ _ _ (by decide)]
    unfold stackRegion
    rw [BitVec.sub_sub]
    rfl
  · change (⟨entry.readReg64 .x1, 64⟩ : Region) = _
    rw [output, sp, localFrame, stackRegion_slice _ _ _ _ (by decide)]
  · change (⟨entry.readReg64 .x0, 32⟩ : Region) = _
    rw [seed]

def seedRegion (before : State) : Region := ⟨before.readReg64 .x0, 32⟩
def expandText (base : Word) : Region := ⟨base + 720#64, 156⟩

structure Geometry (profile : LinkProfile) (base root : Word) (before : State) : Prop where
  space : 1792 ≤ root.toNat
  seedValid : (seedRegion before).Valid
  textValid : (expandText base).Valid
  shaValid : (Crypto.Ed25519.Hash.ARM64.shaRegion profile (base + 880#64)).Valid
  privateSeed : (localFrame root).Disjoint (seedRegion before)
  privateText : (localFrame root).Disjoint (expandText base)
  privateSha : (localFrame root).Disjoint (Crypto.Ed25519.Hash.ARM64.shaRegion profile (base + 880#64))

theorem geometryFromCaller (profile : LinkProfile) (base root : Word) (before entry : State)
    (pc : before.pc = base + 32#64) (sp : before.sp = root - 576#64)
    (projection : CPUProjection entry = CPUProjection (childEntry .expand before))
    (g : Geometry profile base root before) :
    (Crypto.Ed25519.Expand.ARM64.memory (linkProfile profile) (base + 720#64) entry).Layout := by
  let m := Crypto.Ed25519.Expand.ARM64.memory (linkProfile profile) (base + 720#64) entry
  obtain ⟨frame, output, seed⟩ := regions profile base root before entry pc sp projection
  have seedEq : m.seed = seedRegion before := seed
  have sha : m.sha = Crypto.Ed25519.Hash.ARM64.shaRegion profile (base + 880#64) := by
    change (⟨Crypto.Ed25519.Expand.ARM64.shaBase (linkProfile profile) (base + 720#64), 2352⟩ : Region) = _
    rw [sha_address]
    rfl
  have valid := stackRegion_valid root 1792 g.space
  have outputFits : 1216 + 64 ≤ (localFrame root).bytes := by change 1216 + 64 ≤ 1792; decide
  have frameFits : 0 + 1216 ≤ (localFrame root).bytes := by change 0 + 1216 ≤ 1792; decide
  have outputInside : ∀ p, m.output.Contains p → (localFrame root).Contains p := by
    rw [output]
    exact regionSlice_inside _ _ _ valid outputFits
  have frameInside : ∀ p, m.frame.Contains p → (localFrame root).Contains p := by
    rw [frame]
    exact regionSlice_inside _ _ _ valid frameFits
  refine ⟨seed.symm ▸ g.seedValid, output.symm ▸ regionSlice_valid _ _ _ valid outputFits,
    frame.symm ▸ regionSlice_valid _ _ _ valid frameFits, g.textValid, sha.symm ▸ g.shaValid, ?_, ?_, ?_,
    ?_, disjoint_subsets g.privateText outputInside (fun _ h => h), ?_,
    disjoint_subsets g.privateText frameInside (fun _ h => h), ?_⟩
  · intro p hit
    change m.sha.Contains p
    unfold Region.Contains at hit ⊢
    change m.sha.base.toNat ≤ p.toNat ∧ p.toNat < m.sha.base.toNat + 1640 at hit
    change m.sha.base.toNat ≤ p.toNat ∧ p.toNat < m.sha.base.toNat + 2352
    omega
  · intro p hit
    exact g.privateSeed p ⟨outputInside p hit.2, seedEq ▸ hit.1⟩
  · intro p hit
    exact g.privateSeed p ⟨frameInside p hit.2, seedEq ▸ hit.1⟩
  · intro p hit
    exact regionSlices_disjoint _ 0 1216 1216 64 valid (by decide) outputFits p ⟨frame ▸ hit.2, output ▸ hit.1⟩
  · rw [sha]; exact disjoint_subsets g.privateSha outputInside (fun _ h => h)
  · rw [sha]; exact disjoint_subsets g.privateSha frameInside (fun _ h => h)

open Crypto.Ed25519.Expand (Memory)
open Crypto.SHA512OneShot (PermissionView memoryView)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)

private theorem viewPermissions (m : Crypto.Ed25519.Expand.Memory) (layout : m.Layout) (mem : Arm64.Memory)
    (read : ∀ p, m.scope.protected p → mem.canRead p 1 = true)
    (write : ∀ p, m.scope.exclusive p → mem.canWrite p 1 = true)
    (exec : ∀ p, m.text.Contains p ∨ m.shaText.Contains p → mem.canExec p 1 = true) :
    PermissionView m.policy mem := by
  have grants := m.scoped layout mem
  refine ⟨?_, ?_, ?_⟩
  · intro p h
    apply read p
    apply grants.read
    simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree, Bool.and_true,
      Bool.and_eq_true] at h
    exact h.1
  · intro p h
    apply write p
    exact grants.write _ (by simpa only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, Bool.and_true] using h)
  · intro p h
    have permission : ((memoryView m.policy mem).perm p).x = true := by
      simpa only [Arm64.Memory.canExec, Arm64.Memory.allPerm, Bool.and_true] using h
    rw [m.viewPerm] at permission
    unfold Memory.policy at permission
    split at permission
    next inside => exact exec p inside
    split at permission
    · contradiction
    split at permission
    · contradiction
    split at permission <;> contradiction

private theorem read8_view (m : Crypto.Ed25519.Expand.Memory) (mem : Arm64.Memory) (p : Word) :
    (memoryView m.policy mem).read8 p = mem.read8 p := by
  unfold memoryView Arm64.Memory.read8 Arm64.Memory.ofFn
  cases m.policy p <;> rfl

private theorem codeView (m : Crypto.Ed25519.Expand.Memory) (mem : Arm64.Memory) (prog : Program)
    (raw : prog.CodeLoaded mem)
    (inside : ∀ i < prog.code.length,
      m.text.Contains (prog.base + BitVec.ofNat 64 i) ∨ m.shaText.Contains (prog.base + BitVec.ofNat 64 i)) :
    prog.CodeLoaded (memoryView m.policy mem) := by
  obtain ⟨aligned, extent, bytes⟩ := codeLoaded_iff.mp raw
  apply codeLoaded_iff.mpr
  refine ⟨aligned, extent, ?_⟩
  intro i hi
  let p := prog.base + BitVec.ofNat 64 i
  have policy : m.policy p = some Perm.rx := by
    unfold Memory.policy
    rw [if_pos (inside i hi)]
  change (memoryView m.policy mem).read8 p = _ ∧ (memoryView m.policy mem).perm p = _ ∧ _
  refine ⟨(read8_view m mem p).trans (bytes i hi).1, (m.viewPerm mem p).trans policy, ?_⟩
  change (match some (m.policy p, mem.read8 p) with
    | some (some perm, _) => perm.lazyFree | _ => false) = false
  rw [policy]
  rfl

open Crypto.SHA512Blocks.ARM64.Caller (LinkedImage)
open Crypto.SHA512Blocks.ARM64.Caller (wrapper update final)
open Crypto.SHA512Block.ARM64 (blockProgram)
open Crypto.SHA512Block.ARM64 (seedInitProgram)

private theorem read64_view (m : Crypto.Ed25519.Expand.Memory) (mem : Arm64.Memory) (p : Word) :
    (memoryView m.policy mem).read64 p = mem.read64 p := by
  unfold Arm64.Memory.read64
  simp only [read8_view]

set_option maxRecDepth 14000 in
set_option maxHeartbeats 3800000 in
private theorem shaLinkView (m : Crypto.Ed25519.Expand.Memory) (mem : Arm64.Memory) (base : Word)
    (region : m.shaText = ⟨base, 1640⟩) (valid : m.shaText.Valid) (raw : LinkedImage base mem) :
    LinkedImage base (memoryView m.policy mem) := by
  have code (prog : Program) (off : Nat) (address : prog.base = base + BitVec.ofNat 64 off)
      (fit : off + prog.code.length ≤ 1640) (loaded : prog.CodeLoaded mem) :
      prog.CodeLoaded (memoryView m.policy mem) := by
    apply codeView m mem prog loaded
    intro i hi
    refine Or.inr ?_
    rw [address, BitVec.add_assoc, ← BitVec.ofNat_add]
    have atByte := caller_region_contains_offset _ valid (off + i) (by
      rw [region]
      change off + i < 1640
      omega)
    rw [region] at atByte ⊢
    exact atByte
  refine ⟨code _ 0 (by change base = base + 0#64; simp) ?_ raw.wrapper,
    code _ 112 rfl ?_ raw.init, code _ 160 rfl ?_ raw.update, code _ 464 rfl ?_ raw.final,
    code _ 704 rfl ?_ raw.blocks, ?_, ?_, ?_⟩
  · change 0 + (wrapper 0#64).code.length ≤ 1640
    decide +kernel
  · change 112 + (seedInitProgram 0#64).code.length ≤ 1640
    decide +kernel
  · change 160 + (update 0#64).code.length ≤ 1640
    decide +kernel
  · change 464 + (final 0#64).code.length ≤ 1640
    decide +kernel
  · change 704 + (blockProgram 0#64).code.length ≤ 1640
    decide +kernel
  · intro i
    rw [read64_view]
    exact raw.initial i
  · rw [read64_view]
    exact raw.singleBlock
  · intro i
    rw [read64_view]
    exact raw.constants i

structure Resources (profile : LinkProfile) (base root : Word) (before entry : State) : Prop where
  geometry : Geometry profile base root before
  stack : HashStack root entry.mem
  seedRead : ∀ p, (seedRegion before).Contains p → entry.mem.canRead p 1 = true
  textRead : ∀ p, (expandText base).Contains p → entry.mem.canRead p 1 = true
  shaRead : ∀ p, (Crypto.Ed25519.Hash.ARM64.shaRegion profile (base + 880#64)).Contains p →
    entry.mem.canRead p 1 = true
  textExec : ∀ p, (expandText base).Contains p → entry.mem.canExec p 1 = true
  shaExec : ∀ p, (⟨Crypto.Ed25519.Hash.ARM64.shaBase profile (base + 880#64), 1640⟩ : Region).Contains p →
    entry.mem.canExec p 1 = true
  code : (expandProgram (linkProfile profile) (base + 720#64)).CodeLoaded entry.mem
  sha : LinkedImage (Crypto.Ed25519.Hash.ARM64.shaBase profile (base + 880#64)) entry.mem

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2400000 in
def admit (profile : LinkProfile) (base root : Word) (before entry : State)
    (pc : before.pc = base + 32#64) (live : before.status = .Running)
    (sp : before.sp = root - 576#64)
    (projection : CPUProjection entry = CPUProjection (childEntry .expand before))
    (grants : Resources profile base root before entry) (seed : Vector UInt8 32)
    (seedAt : ∀ i : Fin 32, entry.mem.read8 (before.readReg64 .x0 + BitVec.ofNat 64 i.val) = seed[i.val].toBitVec) :
    Invocation (base + 720#64) (linkProfile profile) := by
  let m := Crypto.Ed25519.Expand.ARM64.memory (linkProfile profile) (base + 720#64) entry
  have regs := setup base before entry pc projection
  have layout := geometryFromCaller profile base root before entry pc sp projection grants.geometry
  have descriptors := regions profile base root before entry pc sp projection
  have seedEq : m.seed = seedRegion before := descriptors.2.2
  have shaEq : m.sha = Crypto.Ed25519.Hash.ARM64.shaRegion profile (base + 880#64) := by
    change (⟨Crypto.Ed25519.Expand.ARM64.shaBase (linkProfile profile) (base + 720#64), 2352⟩ : Region) = _
    rw [sha_address]
    rfl
  have textEq : m.shaText = ⟨Crypto.Ed25519.Hash.ARM64.shaBase profile (base + 880#64), 1640⟩ := by
    change (⟨Crypto.Ed25519.Expand.ARM64.shaBase (linkProfile profile) (base + 720#64), 1640⟩ : Region) = _
    rw [sha_address]
  have frameTop : entry.sp = root - 576#64 := regs.2.1.trans sp
  have frameSpace : 1216 ≤ entry.sp.toNat := by
    rw [frameTop, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 576 ≤ root.toNat; have := grants.stack.space; omega))]
    change 1216 ≤ root.toNat - 576
    have := grants.stack.space
    omega
  have frameAlign : entry.sp.toNat % 16 = 0 := by
    have aligned : entry.sp &&& 15#64 = 0#64 := by
      rw [frameTop]
      exact Crypto.Ed25519.PublicKey.ARM64.subAligned _ 576 (by have := grants.stack.space; omega) (by decide)
        grants.stack.aligned
    have bits := congrArg BitVec.toNat aligned
    rw [BitVec.toNat_and, show (15#64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at bits
    exact bits
  have outputAlign : (entry.readReg64 .x1).toNat % 8 = 0 := by
    rw [regs.2.2.2.2, ← regs.2.1]
    omega
  have stackValid := stackRegion_valid root 1792 grants.stack.space
  have exclusive : ∀ p, m.scope.exclusive p → (localFrame root).Contains p := by
    intro p hit
    rcases hit with output | frame
    · exact regionSlice_inside _ _ _ stackValid (by decide : 1216 + 64 ≤ 1792) p (descriptors.2.1 ▸ output)
    · exact regionSlice_inside _ _ _ stackValid (by decide : 0 + 1216 ≤ 1792) p (descriptors.1 ▸ frame)
  have view : PermissionView m.policy entry.mem := by
    apply viewPermissions m layout
    · intro p hit
      rcases hit with (seedHit | textHit | shaHit) | own
      · exact grants.seedRead p (seedEq ▸ seedHit)
      · exact grants.textRead p textHit
      · exact grants.shaRead p (shaEq ▸ shaHit)
      · exact grants.stack.readable p (exclusive p own)
    · exact fun p hit => grants.stack.writable p (exclusive p hit)
    · rintro p (textHit | shaHit)
      · exact grants.textExec p textHit
      · exact grants.shaExec p (textEq ▸ shaHit)
  refine { cpu := entry, seed := seed, space := frameSpace, stackAlign := frameAlign, digestAlign := outputAlign
           pc := regs.1, live := regs.2.2.1.trans live, layout := layout, grants := view
           seedBytes := ?_, code := ?_, shaCode := ?_ }
  · intro i
    rw [regs.2.2.2.1]
    exact seedAt i
  · apply codeView m _ _ grants.code
    intro i hi
    apply Or.inl
    have measured : ∀ profile, (expandProgram (linkProfile profile) 0#64).code.length = 156 := by
      intro p
      cases p <;> decide +kernel
    exact caller_region_contains_offset _ grants.geometry.textValid i
      (by change i < 156; rw [← measured profile]; exact hi)
  · change LinkedImage (Crypto.Ed25519.Expand.ARM64.shaBase (linkProfile profile) (base + 720#64))
      (memoryView m.policy entry.mem)
    rw [sha_address]
    have shaTextValid : m.shaText.Valid := by
      have equal : m.shaText = regionSlice m.sha 0 1640 := by
        rw [textEq, shaEq]
        change (⟨(Crypto.Ed25519.Hash.ARM64.shaRegion profile (base + 880#64)).base, 1640⟩ : Region) = _
        simp only [regionSlice, BitVec.add_zero]
      rw [equal]
      exact regionSlice_valid _ 0 1640 layout.shaValid (by change 0 + 1640 ≤ 2352; decide)
    exact shaLinkView m entry.mem _ textEq shaTextValid grants.sha

private theorem oneCell {a b : Arm64.Memory} {p : Word} (same : b.cells p = a.cells p) :
    CellsOnRange b a p 1 := by
  intro i radius
  have zero : i = 0 := by omega
  simpa [zero] using same

set_option maxRecDepth 14000 in
set_option maxHeartbeats 3500000 in
theorem Resources.transferWithStack {profile base root before old actual}
    (r : Resources profile base root before old)
    (stack : HashStack root actual.mem)
    (seed : ∀ p, (seedRegion before).Contains p → actual.mem.cells p = old.mem.cells p)
    (text : ∀ p, (expandText base).Contains p → actual.mem.cells p = old.mem.cells p)
    (sha : ∀ p, (Crypto.Ed25519.Hash.ARM64.shaRegion profile (base + 880#64)).Contains p →
      actual.mem.cells p = old.mem.cells p) :
    Resources profile base root before actual := by
  let region := Crypto.Ed25519.Hash.ARM64.shaRegion profile (base + 880#64)
  have cover (off n : Nat) (fit : off + n ≤ 2352) :
      CellsOnRange actual.mem old.mem (region.base + BitVec.ofNat 64 off) n := by
    intro i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact sha _ (caller_region_contains_offset _ r.geometry.shaValid _ (by change off + i < 2352; omega))
  have shaCode (prog : Program) (off : Nat) (pc : prog.base = region.base + BitVec.ofNat 64 off)
      (fit : off + prog.code.length ≤ 2352) (code : prog.CodeLoaded old.mem) :
      prog.CodeLoaded actual.mem := by
    apply codeLoaded_of_cells code
    rw [pc]
    exact cover off _ fit
  have shaWord (off : Nat) (fit : off + 8 ≤ 2352) :
      actual.mem.read64 (region.base + BitVec.ofNat 64 off) =
        old.mem.read64 (region.base + BitVec.ofNat 64 off) :=
    readSized_cells_eq _ _ _ .X64 false (cover off 8 fit)
  refine ⟨r.geometry, stack, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun p hit => (canRead_cells_eq _ _ _ 1 (oneCell (seed p hit))).trans (r.seedRead p hit)
  · exact fun p hit => (canRead_cells_eq _ _ _ 1 (oneCell (text p hit))).trans (r.textRead p hit)
  · exact fun p hit => (canRead_cells_eq _ _ _ 1 (oneCell (sha p hit))).trans (r.shaRead p hit)
  · exact fun p hit => (canExec_cells_eq _ _ _ 1 (oneCell (text p hit))).trans (r.textExec p hit)
  · intro p hit
    have inside : region.Contains p := by
      unfold Region.Contains at hit ⊢
      change region.base.toNat ≤ p.toNat ∧ p.toNat < region.base.toNat + 1640 at hit
      change region.base.toNat ≤ p.toNat ∧ p.toNat < region.base.toNat + 2352
      omega
    exact (canExec_cells_eq _ _ _ 1 (oneCell (sha p inside))).trans (r.shaExec p hit)
  · apply codeLoaded_of_cells r.code
    intro i hi
    apply text
    have measured : ∀ profile, (expandProgram (linkProfile profile) 0#64).code.length = 156 := by
      intro p
      cases p <;> decide +kernel
    exact caller_region_contains_offset _ r.geometry.textValid i
      (by change i < 156; rw [← measured profile]; exact hi)
  · refine ⟨shaCode _ 0 (by change region.base = region.base + 0#64; simp) ?_ r.sha.wrapper,
      shaCode _ 112 rfl ?_ r.sha.init, shaCode _ 160 rfl ?_ r.sha.update, shaCode _ 464 rfl ?_ r.sha.final,
      shaCode _ 704 rfl ?_ r.sha.blocks, ?_, ?_, ?_⟩
    · change 0 + (wrapper 0#64).code.length ≤ 2352
      decide +kernel
    · change 112 + (seedInitProgram 0#64).code.length ≤ 2352
      decide +kernel
    · change 160 + (update 0#64).code.length ≤ 2352
      decide +kernel
    · change 464 + (final 0#64).code.length ≤ 2352
      decide +kernel
    · change 704 + (blockProgram 0#64).code.length ≤ 2352
      decide +kernel
    · intro i
      have lane := shaWord (2280 + 8 * i.val) (by have := i.isLt; omega)
      rw [BitVec.ofNat_add, ← BitVec.add_assoc] at lane
      exact lane.trans (r.sha.initial i)
    · exact (shaWord 2344 (by decide)).trans r.sha.singleBlock
    · intro i
      have lane := shaWord (1640 + 8 * i.val) (by have := i.isLt; omega)
      rw [BitVec.ofNat_add, ← BitVec.add_assoc] at lane
      exact lane.trans (r.sha.constants i)

theorem Resources.transfer {profile base root before old actual}
    (r : Resources profile base root before old)
    (stack : ∀ p, (localFrame root).Contains p → actual.mem.cells p = old.mem.cells p)
    (seed : ∀ p, (seedRegion before).Contains p → actual.mem.cells p = old.mem.cells p)
    (text : ∀ p, (expandText base).Contains p → actual.mem.cells p = old.mem.cells p)
    (sha : ∀ p, (Crypto.Ed25519.Hash.ARM64.shaRegion profile (base + 880#64)).Contains p →
      actual.mem.cells p = old.mem.cells p) : Resources profile base root before actual :=
  r.transferWithStack (r.stack.transfer stack) seed text sha

#print axioms sha_address
#print axioms setup
#print axioms regions
#print axioms geometryFromCaller
#print axioms viewPermissions
#print axioms codeView
#print axioms shaLinkView
#print axioms admit
#print axioms Resources.transfer

end Expander
end Crypto.Ed25519.Sign.ARM64
