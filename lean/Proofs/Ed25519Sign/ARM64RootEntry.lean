import Proofs.Ed25519Sign.ARM64Entry
import Proofs.Ed25519Sign.ARM64ExpandSchedule
import Proofs.Ed25519Sign.ARM64ScheduleGrants

namespace Crypto.Ed25519.Sign.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Reference.SHA512Block (Word)
open Crypto.Ed25519.Hash.ARM64 (LinkProfile)
open Crypto.HMACSHA256 (stackRegion_valid stackRegion_slice regionSlice_inside regionSlice_valid)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_outside savedRegister)
open Crypto.Ed25519.PointEncode.ARM64 (platformCompose)
open Crypto.Poly1305.ARM64 (NativeABIFields)

def rootText (base : Word) : Region := ⟨base, 300⟩

structure EntryInput (profile : LinkProfile) (base : Word) (scope : BorrowScope) (s : State) where
  pc : s.pc = base
  live : s.status = .Running
  code : (program base).CodeLoaded s.mem
  textValid : (rootText base).Valid
  textSeparate : (localFrame s.sp).Disjoint (rootText base)
  textOwned : ∀ p, (rootText base).Contains p → scope.protected p
  seed : Vector UInt8 32
  seedAt : ∀ i : Fin 32, s.mem.read8 (s.readReg64 .x0 + BitVec.ofNat 64 i.val) = seed[i.val].toBitVec
  expand : Expander.Resources profile base s.sp s s
  padding : Expander.PaddingBytes (Crypto.Ed25519.Hash.ARM64.shaBase profile (base + 880#64)) s.mem
  owned : Expander.Footprint scope profile base s.sp s

private theorem frameMemOutside {s : State} (stack : HashStack s.sp s.mem) (p : Word)
    (outside : ¬(localFrame s.sp).Contains p) : (frameMem s 96#64).cells p = s.mem.cells p := by
  have frame := stackRegion_valid s.sp 1792 stack.space
  have tail := stackRegion_slice s.sp 1792 1696 96 (by decide)
  have valid : (⟨s.sp - 96#64, 96⟩ : Region).Valid :=
    tail ▸ regionSlice_valid (localFrame s.sp) 1696 96 frame (by change 1696 + 96 ≤ 1792; decide)
  apply writeWords_outside
  exact caller_outside_delta _ valid p (fun h => outside (regionSlice_inside (localFrame s.sp) 1696 96 frame
    (by change 1696 + 96 ≤ 1792; decide) p (tail ▸ h)))

structure Entered {profile : LinkProfile} {base : Word} {scope : BorrowScope} {s : State}
    (c : EntryInput profile base scope s) (out : State) where
  expand : Expander.Input profile base s.sp scope out
  seed : expand.seed = c.seed
  input : out.readReg64 .x0 = s.readReg64 .x0
  message : out.readReg64 .x1 = s.readReg64 .x1
  signature : out.readReg64 .x2 = s.readReg64 .x2
  saves : ∀ i : Fin 12, out.mem.read64 (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) =
    s.readReg64 (savedRegister i.val)
  outside : ∀ p, scope.protected p → ¬(localFrame s.sp).Contains p → out.mem.cells p = s.mem.cells p
  platform : NativeABIFields s out

private theorem programSize (base : Word) : (program base).code.length = 300 := by
  change (program 0#64).code.length = 300
  decide +kernel

private theorem keepsRootCode {profile base scope} {s out : State} (c : EntryInput profile base scope s)
    (outside : ∀ p, scope.protected p → ¬(localFrame s.sp).Contains p → out.mem.cells p = s.mem.cells p) :
    (program base).CodeLoaded out.mem := by
  apply codeLoaded_of_cells c.code
  intro i fits
  rw [programSize] at fits
  have hit := caller_region_contains_offset (rootText base) c.textValid i fits
  exact outside _ (c.textOwned _ hit) (fun h => c.textSeparate _ ⟨h, hit⟩)

private theorem retagResources {profile base root} {s out : State}
    (pointer : Expander.seedRegion out = Expander.seedRegion s)
    (r : Expander.Resources profile base root s out) : Expander.Resources profile base root out out := by
  have geometry : Expander.Geometry profile base root out := by
    refine ⟨r.geometry.space, ?_, r.geometry.textValid, r.geometry.shaValid, ?_,
      r.geometry.privateText, r.geometry.privateSha⟩
    · rw [pointer]
      exact r.geometry.seedValid
    · rw [pointer]
      exact r.geometry.privateSeed
  refine ⟨geometry, r.stack, ?_, r.textRead, r.shaRead, r.textExec, r.shaExec, r.code, r.sha⟩
  rw [pointer]
  exact r.seedRead

private theorem retagFootprint {profile base root scope} {s out : State}
    (pointer : Expander.seedRegion out = Expander.seedRegion s)
    (r : Expander.Footprint scope profile base root s) : Expander.Footprint scope profile base root out := by
  refine ⟨r.stack, ?_, r.text, r.sha⟩
  rw [pointer]
  exact r.seed

private theorem seedRead {profile base scope} {s out : State} (c : EntryInput profile base scope s)
    (pointer : out.readReg64 .x0 = s.readReg64 .x0)
    (outside : ∀ p, scope.protected p → ¬(localFrame s.sp).Contains p → out.mem.cells p = s.mem.cells p)
    (i : Fin 32) :
    out.mem.read8 (out.readReg64 .x0 + BitVec.ofNat 64 i.val) = c.seed[i.val].toBitVec := by
  rw [pointer]
  have inSeed := caller_region_contains_offset (Expander.seedRegion s) c.expand.geometry.seedValid i.val i.isLt
  exact (read8_of_cell _ (outside _ (c.owned.seed _ inSeed)
    (fun h => c.expand.geometry.privateSeed _ ⟨h, inSeed⟩))).trans (c.seedAt i)

private theorem sameStatus {s t : State} (view : CPUProjection s = CPUProjection t) :
    s.status = t.status := by
  have h := congrArg State.status view
  exact h

private theorem enteredLive {s out : State} (view : CPUProjection out = CPUProjection (entered s))
    (live : s.status = .Running) (enteredStatus : (entered s).status = s.status) :
    out.status = .Running :=
  Eq.trans (sameStatus view) (Eq.trans enteredStatus live)

open private decodedPlatform from Proofs.Ed25519Sign.ARM64SavedArgs in
private theorem entryPlatform (s : State) : NativeABIFields s (entered s) :=
  decodedPlatform save s (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2600000 in
private def enteredFacts {profile base scope s out} (c : EntryInput profile base scope s)
    (view : CPUProjection out = CPUProjection (entered s))
    (held : SameCellsOn scope.protected (frameMem s 96#64) out.mem)
    (stack : HashStack s.sp out.mem) : Entered c out := by
  have text (i : Nat) (fit : i < 300) : scope.protected (base + BitVec.ofNat 64 i) :=
    c.textOwned _ (caller_region_contains_offset _ c.textValid i fit)
  have effect := entry_effect s c.expand.stack
  have reg (r : Reg) : out.readReg64 r = (entered s).readReg64 r := by
    rw [← projection_read64 out, view, projection_read64]
  have pointer : out.readReg64 .x0 = s.readReg64 .x0 := (reg _).trans effect.2.2.2.2.1
  have seedRegion : Expander.seedRegion out = Expander.seedRegion s := by
    unfold Expander.seedRegion
    rw [pointer]
  have outside (p : Word) (own : scope.protected p) (other : ¬(localFrame s.sp).Contains p) :
      out.mem.cells p = s.mem.cells p := (held p own).symm.trans (frameMemOutside c.expand.stack p other)
  have code := keepsRootCode c outside
  have newResources := c.expand.transferWithStack (actual := out) stack
    (fun p h => outside p (c.owned.seed p h) (fun g => c.expand.geometry.privateSeed p ⟨g, h⟩))
    (fun p h => outside p (c.owned.text p h) (fun g => c.expand.geometry.privateText p ⟨g, h⟩))
    (fun p h => outside p (c.owned.sha p h) (fun g => c.expand.geometry.privateSha p ⟨g, h⟩))
  have resources := retagResources seedRegion newResources
  have atPC : out.pc = base + 32#64 := by
    have h := congrArg State.pc view
    simp only [projection_pc] at h
    exact h.trans (effect.2.1.trans (congrArg (· + 32#64) c.pc))
  have running := enteredLive view c.live effect.2.2.1
  have sp : out.sp = s.sp - 576#64 := by
    have h := congrArg State.sp view
    simp only [projection_sp] at h
    exact h.trans effect.1
  have padding := c.padding.transfer (n := out.mem) (fun i j => by
    have off := Expander.paddingOffsetFits i
    have hit := caller_region_contains_offset
      (Crypto.Ed25519.Hash.ARM64.shaRegion profile (base + 880#64)) c.expand.geometry.shaValid
      (Expander.paddingOffsets[i.val] + j.val)
      (by change Expander.paddingOffsets[i.val] + j.val < 2352; have := j.isLt; omega)
    exact outside _ (c.owned.sha _ hit) (fun privateHit => c.expand.geometry.privateSha _ ⟨privateHit, hit⟩))
  let input : Expander.Input profile base s.sp scope out :=
    ⟨atPC, running, sp, code, text, c.seed, seedRead c pointer outside, resources, padding,
      retagFootprint seedRegion c.owned⟩
  exact ⟨input, rfl, pointer, (reg _).trans effect.2.2.2.2.2.1,
    (reg _).trans effect.2.2.2.2.2.2, entered_saved_slots c.expand.stack c.owned.stack held, outside,
    platformCompose (entryPlatform s) (Expander.platformFromProjection view)⟩

theorem enter {profile base scope s} (c : EntryInput profile base scope s)
    (env : BorrowEnvironment scope (fun _ => True)) (tick : Nat) :
    ∃ out, (∀ fpcr, Schedule env tick ⟨s, fpcr⟩ (entryTrace base s.sp) ⟨out, fpcr⟩) ∧ Nonempty (Entered c out) := by
  have text (i : Nat) (fit : i < 300) : scope.protected (base + BitVec.ofNat 64 i) :=
    c.textOwned _ (caller_region_contains_offset _ c.textValid i fit)
  obtain ⟨out, path, view, held⟩ :=
    entry_scheduled c.pc c.live c.code c.expand.stack text c.owned.stack env tick
  have stack := (path 0#32).keepsStack s.sp (fun p h => .inr (c.owned.stack p h)) c.expand.stack
  exact ⟨out, path, ⟨enteredFacts c view held stack⟩⟩

#print axioms enter

end Crypto.Ed25519.Sign.ARM64
