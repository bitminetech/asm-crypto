import Proofs.Ed25519PublicKey.X86QualifiedCaller
import Proofs.Ed25519Expand.X86Equal

namespace Crypto.Ed25519.PublicKey.X86_64.Qualified

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint
  stackRegion_valid stackRegion_slice)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.SHA512Blocks.X86_64.Caller (LinkedImage)

structure ExpandABI (base : Val) (root entered : Cpu) : Prop where
  pc : entered.rip = expandBase base
  live : entered.ms = none
  seed : entered.regs.get .rdi = root.regs.get .rdi
  result : entered.regs.get .rsi = root.regs.get .rsp - 248#64
  stack : entered.regs.get .rsp = root.regs.get .rsp - 256#64
  link : entered.mem.readSize .q (entered.regs.get .rsp) = base + 32#64

structure Layout (profile : LinkProfile) (base : Val) (root : Cpu) (auth : Authority) : Prop where
  stackSpace : 1416 ≤ (root.regs.get .rsp).toNat
  stackAligned : (root.regs.get .rsp).toNat % 16 = 8
  seedValid : (seedRegion root).Valid
  canonical : ∀ p, (scope profile base root).protected p → X86.canonical p = true
  readSeed : ∀ p, (seedRegion root).Contains p → auth.readable p
  readStack : ∀ p, (rootFrame root).Contains p → auth.readable p
  writeStack : ∀ p, (rootFrame root).Contains p → auth.writable p
  separate : ∀ p, (scope profile base root).shared p → ¬(scope profile base root).exclusive p

structure ExpandText (profile : LinkProfile) (base : Val) (entered : Cpu) (auth : Authority) : Prop where
  rootRegion : (Expand.X86_64.rootImage profile (expandBase base)).Valid
  shaRegion : (Expand.X86_64.shaImage profile (expandBase base)).Valid
  rootExec : ∀ p, (Expand.X86_64.rootImage profile (expandBase base)).Contains p → auth.executable p
  shaExec : ∀ p, (Expand.X86_64.shaImage profile (expandBase base)).Contains p → auth.executable p
  shaRead : ∀ p, (Expand.X86_64.shaImage profile (expandBase base)).Contains p → auth.readable p
  returnCanonical : X86.canonical (base + 32#64) = true
  rootCode : loaded (Expand.X86_64.expandImage profile) (expandBase base) entered
  shaCode : LinkedImage (expandBase base + Expand.X86_64.hashOffset profile) entered

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
def expandCall {profile base root entered auth} (layout : Layout profile base root auth)
    (args : ExpandABI base root entered) (image : ExpandText profile base entered auth)
    (seed : Vector UInt8 32)
    (seedBytes : ∀ i : Fin 32, entered.mem.read ((seedRegion root).base + BitVec.ofNat 64 i.val) =
      seed[i.val].toBitVec) : Expand.X86_64.Invocation (expandBase base) profile := by
  have frameRoot : (rootFrame root).Valid := stackRegion_valid _ _ layout.stackSpace
  have source : Expand.X86_64.seedRegion entered = seedRegion root := by
    unfold Expand.X86_64.seedRegion seedRegion
    rw [args.seed]
  have frame : Expand.X86_64.frameRegion entered = regionSlice (rootFrame root) 0 1160 := by
    unfold Expand.X86_64.frameRegion
    rw [args.stack, rootFrame, stackRegion_slice _ _ _ _ (by decide)]
    unfold Crypto.HMACSHA256.stackRegion
    rw [BitVec.sub_sub]
    rfl
  have output : Expand.X86_64.outputRegion entered = regionSlice (rootFrame root) 1168 64 := by
    unfold Expand.X86_64.outputRegion
    rw [args.result, rootFrame, stackRegion_slice _ _ _ _ (by decide)]
  have link : Expand.X86_64.linkRegion entered = regionSlice (rootFrame root) 1160 8 := by
    unfold Expand.X86_64.linkRegion
    rw [args.stack, rootFrame, stackRegion_slice _ _ _ _ (by decide)]
  have inside (off n : Nat) (fit : off + n ≤ 1416) (p : Val)
      (held : (regionSlice (rootFrame root) off n).Contains p) : (rootFrame root).Contains p :=
    regionSlice_inside _ _ _ frameRoot fit p held
  have outputHeld (p : Val) (h : (Expand.X86_64.outputRegion entered).Contains p) :
      (rootFrame root).Contains p := inside 1168 64 (by decide) p (output ▸ h)
  have frameHeld (p : Val) (h : (Expand.X86_64.frameRegion entered).Contains p) :
      (rootFrame root).Contains p := inside 0 1160 (by decide) p (frame ▸ h)
  have linkHeld (p : Val) (h : (Expand.X86_64.linkRegion entered).Contains p) :
      (rootFrame root).Contains p := inside 1160 8 (by decide) p (link ▸ h)
  have seedShared (p : Val) (h : (Expand.X86_64.seedRegion entered).Contains p) :
      (scope profile base root).shared p := .inr (.inl (source ▸ h))
  have rootShared (p : Val) (h : (Expand.X86_64.rootImage profile (expandBase base)).Contains p) :
      (scope profile base root).shared p := .inr (.inr (.inr (.inr (.inl h))))
  have shaShared (p : Val) (h : (Expand.X86_64.shaImage profile (expandBase base)).Contains p) :
      (scope profile base root).shared p := .inr (.inr (.inr (.inr (.inr (.inl h)))))
  have outValid : (Expand.X86_64.outputRegion entered).Valid := by
    rw [output]
    exact regionSlice_valid _ _ _ frameRoot (by change _ ≤ 1416; decide)
  have sp : (entered.regs.get .rsp).toNat = (root.regs.get .rsp).toNat - 256 := by
    rw [args.stack, BitVec.toNat_sub_of_le
      (Nat.le_trans (by decide : (256#64 : Val).toNat ≤ 1416) layout.stackSpace)]
    rfl
  have resultAddr : (entered.regs.get .rsi).toNat = (root.regs.get .rsp).toNat - 248 := by
    rw [args.result, BitVec.toNat_sub_of_le
      (Nat.le_trans (by decide : (248#64 : Val).toNat ≤ 1416) layout.stackSpace)]
    rfl
  refine ⟨entered, seed, auth, args.pc, args.live, ?_, outValid, ?_,
    by rw [sp]; have := layout.stackSpace; omega,
    by rw [sp]; have := layout.stackSpace; have := layout.stackAligned; omega,
    ?_, image.rootRegion, image.shaRegion,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun p h => layout.readSeed p (source ▸ h), fun p h => layout.readStack p (linkHeld p h),
    fun p h => layout.readStack p (frameHeld p h), image.shaRead, ?_,
    fun p h => layout.writeStack p (frameHeld p h), fun p h => layout.writeStack p (outputHeld p h),
    image.rootExec, image.shaExec, args.link.symm ▸ image.returnCanonical, image.rootCode, image.shaCode, ?_⟩
  · rw [source]
    exact layout.seedValid
  · rw [resultAddr]
    have := layout.stackAligned
    have := layout.stackSpace
    omega
  · rw [link]
    exact regionSlice_valid _ _ _ frameRoot (by change _ ≤ 1416; decide)
  · exact fun p h => layout.separate p (seedShared p h.2) (.inl (outputHeld p h.1))
  · intro p h
    rw [output, frame] at h
    exact regionSlices_disjoint _ 0 1160 1168 64 frameRoot (by decide)
      (by change _ ≤ 1416; decide) p ⟨h.2, h.1⟩
  · intro p h
    rw [output, link] at h
    exact regionSlices_disjoint _ 1160 8 1168 64 frameRoot (by decide)
      (by change _ ≤ 1416; decide) p ⟨h.2, h.1⟩
  · exact fun p h => layout.separate p (rootShared p h.2) (.inl (outputHeld p h.1))
  · exact fun p h => layout.separate p (shaShared p h.2) (.inl (outputHeld p h.1))
  · exact fun p h => layout.separate p (seedShared p h.2) (.inl (frameHeld p h.1))
  · exact fun p h => layout.separate p (rootShared p h.2) (.inl (frameHeld p h.1))
  · exact fun p h => layout.separate p (shaShared p h.2) (.inl (frameHeld p h.1))
  · exact fun p h => layout.canonical p (expandIncluded layout.stackSpace args.stack args.seed args.result |>.1 p h)
  · intro j h
    have fit : j < (Expand.X86_64.outputRegion entered).bytes := by change j < 64; rcases h with rfl | rfl <;> decide
    exact layout.readStack _ (outputHeld _ (caller_region_contains_offset _ outValid j fit))
  · intro i
    rw [args.seed]
    exact seedBytes i

open Crypto.X86_64 (Environment ReportedAccess)

theorem expandPaired {profile base rootA rootB enteredA enteredB authA authB}
    (layoutA : Layout profile base rootA authA) (layoutB : Layout profile base rootB authB)
    (argsA : ExpandABI base rootA enteredA) (argsB : ExpandABI base rootB enteredB)
    (a b : Expand.X86_64.Invocation (expandBase base) profile)
    (startA : a.cpu = enteredA) (startB : b.cpu = enteredB)
    (authorityA : a.authority = authA) (authorityB : b.authority = authB)
    (stack : rootA.regs.get .rsp = rootB.regs.get .rsp) (seed : rootA.regs.get .rdi = rootB.regs.get .rdi)
    (envA : Environment (scope profile base rootA)) (envB : Environment (scope profile base rootB)) (tick : Nat) :
    ∃ events outA outB, events.length ≤ 25033 ∧
      Scheduled profile base authA envA tick a.cpu events outA ∧
      Scheduled profile base authB envB tick b.cpu events outB ∧
      Expand.X86_64.NativeResult a outA ∧ Expand.X86_64.NativeResult b outB ∧
      (∀ e ∈ events, CallAccess a.scope (ReportedAccess e.1 e.2.1 e.2.2)) ∧
      (∀ e ∈ events, CallAccess b.scope (ReportedAccess e.1 e.2.1 e.2.2)) := by
  have insideA : Contained a.scope (scope profile base rootA) := by
    change Contained (Expand.X86_64.rootScope profile (expandBase base) a.cpu) _
    rw [startA]
    exact expandIncluded layoutA.stackSpace argsA.stack argsA.seed argsA.result
  have insideB : Contained b.scope (scope profile base rootB) := by
    change Contained (Expand.X86_64.rootScope profile (expandBase base) b.cpu) _
    rw [startB]
    exact expandIncluded layoutB.stackSpace argsB.stack argsB.seed argsB.result
  have same : a.PubliclyAgrees b := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [startA, startB, argsA.stack, argsB.stack, stack]
    · rw [startA, startB, argsA.seed, argsB.seed, seed]
    · rw [startA, startB, argsA.result, argsB.result, stack]
    · rw [startA, startB, argsA.link, argsB.link]
  obtain ⟨events, _, _, pathA, pathB, resultA, resultB, bound⟩ := Expand.X86_64.paired same
  obtain ⟨outA, ranA, nativeA⟩ := Expand.X86_64.lift_native a (insideA.environment envA tick) pathA resultA
  obtain ⟨outB, ranB, nativeB⟩ := Expand.X86_64.lift_native b (insideB.environment envB tick) pathB resultB
  exact ⟨events, outA, outB, bound,
    by simpa only [Nat.add_zero, authorityA] using Scheduled.ofExpand insideA envA tick ranA (pathA.borrowed a.scoped),
    by simpa only [Nat.add_zero, authorityB] using Scheduled.ofExpand insideB envB tick ranB (pathB.borrowed b.scoped), nativeA, nativeB, pathA.borrowed a.scoped, pathB.borrowed b.scoped⟩

end Crypto.Ed25519.PublicKey.X86_64.Qualified
