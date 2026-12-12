import Proofs.KzgRootsOfUnity.Qualified.ARMPrelude
import Proofs.KzgRootsOfUnity.Qualified.ARMGrants
import Proofs.KzgRootsOfUnity.Output
import Proofs.KzgFrPow.ARMFPCR
import Proofs.KzgFrFromU64.ARMEqual

set_option autoImplicit false
set_option maxRecDepth 16000

namespace Crypto.Kzg.RootsOfUnity.Qualified.ARM64

open Arm64 (State)
open Crypto.Baseline (Region BorrowScope)
open Crypto.ARM64.Imported (InstructionObservation caller_region_read caller_region_write caller_region_contains_offset)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid stackRegion_slice stackRegion_aligned regionSlice
  regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions frameMem read64_eq_of_cells)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Kzg.FrPow (limb)
open Crypto.Kzg.FrPow.ARM64 (SaveGrants)
open Crypto.Kzg.FrInverse (oneWords)
open Crypto.Kzg.FrSub (modulusWords)
open Crypto.Kzg.FrMul (negInverse)
open Crypto.Kzg.FrFromU64 (radixSquared)

def frameArea (s : State) : Region := stackRegion s.sp 368
def orderArea (s : State) : Region := ⟨s.readReg64 .x0, 8⟩
def tableArea (s : State) (order : Nat) : Region := outputRegion (s.readReg64 .x1) order
def rootCode (base : Word) : Region := ⟨base, 252⟩
def exponentPool (base : Word) : Region := ⟨exponentAddress base, 32⟩
def rootOne (base : Word) : Region := ⟨base + BitVec.ofNat 64 arm64OneOffset, 32⟩
def generatorRadix (base : Word) := Crypto.Kzg.FrFromU64.ARM64.radixRegion (fromU64Base base)
def modulusPool (base : Word) := Crypto.Kzg.FrMul.ARM64.modulusRegion (multiplyBase base)

def fixedRegions (base : Word) (s : State) : List Region :=
  [rootCode base, Crypto.Kzg.FrFromU64.ARM64.codeRegion (fromU64Base base),
   Crypto.Kzg.FrPow.ARM64.codeRegion (powerBase base), Crypto.Kzg.FrMul.ARM64.programRegion (multiplyBase base),
   modulusPool base, generatorRadix base, Crypto.Kzg.FrPow.ARM64.oneRegion (powerBase base),
   exponentPool base, rootOne base, orderArea s]

def scope (base : Word) (s : State) (order : Nat) : BorrowScope where
  shared p := ∃ r ∈ fixedRegions base s, r.Contains p
  exclusive p := (frameArea s).Contains p ∨ (tableArea s order).Contains p

structure Invocation (base : Word) (s : State) (order : Nat) : Prop where
  pc : s.pc = base
  live : s.status = .Running
  validOrder : ValidOrder order
  orderValue : orderWord s = BitVec.ofNat 64 order
  loaded : ∀ tag, (imageAt base tag).CodeLoaded s.mem
  stackSpace : 368 ≤ s.sp.toNat
  stackAlignment : s.sp.toNat % 16 = 0
  linkAlignment : (s.readReg64 .lr).toNat % 4 = 0
  inputAlignment : (orderArea s).base.toNat % 8 = 0
  outputAlignment : (tableArea s order).base.toNat % 8 = 0
  sourceAlignment : base.toNat % 8 = 0
  destinationValid : (tableArea s order).Valid
  localSeparate : (frameArea s).Disjoint (tableArea s order)
  stackFixed : ∀ region ∈ fixedRegions base s, (frameArea s).Disjoint region
  outputFixed : ∀ region ∈ fixedRegions base s, (tableArea s order).Disjoint region
  validFixed : ∀ region ∈ fixedRegions base s, region.Valid
  stackRead : ∀ p, (frameArea s).Contains p → s.mem.canRead p 1 = true
  stackWrite : ∀ p, (frameArea s).Contains p → s.mem.canWrite p 1 = true
  tableRead : ∀ p, (tableArea s order).Contains p → s.mem.canRead p 1 = true
  tableWrite : ∀ p, (tableArea s order).Contains p → s.mem.canWrite p 1 = true
  sharedRead : ∀ region ∈ fixedRegions base s, ∀ p, region.Contains p → s.mem.canRead p 1 = true
  exponentBytes : ∀ i : Fin 4,
    s.mem.read64 (exponentAddress base + BitVec.ofNat 64 (8 * i.val)) = limb modulusMinusOne i.val
  oneBytes : readLimbs s.mem (rootOne base).base = oneWords
  powerOneBytes : readLimbs s.mem (Crypto.Kzg.FrPow.ARM64.oneRegion (powerBase base)).base = oneWords
  radixBytes : (readLimbs s.mem (generatorRadix base).base).value = radixSquared
  modulusBytes : readLimbs s.mem (modulusPool base).base = modulusWords
  inverseBytes : s.mem.read64 ((modulusPool base).base + 32#64) = BitVec.ofNat 64 negInverse

structure ScopedInvocation (base : Word) (s : State) (order : Nat) : Prop extends Invocation base s order where
  permissions : ScopedPermissions (scope base s order) s.mem

theorem aligned_mask {p : Word} (aligned : p.toNat % 16 = 0) : p &&& 15#64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  change (p &&& 15#64).toNat = 0
  rw [BitVec.toNat_and, show (15#64 : Word).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  exact aligned

theorem Invocation.frameValid {base : Word} {s : State} {order : Nat} (a : Invocation base s order) :
    (frameArea s).Valid :=
  stackRegion_valid _ _ a.stackSpace

theorem save_slot (s : State) :
    regionSlice (frameArea s) 272 96 = stackRegion s.sp 96 := by
  rw [frameArea, stackRegion_slice _ _ _ _ (by decide)]
  rfl

theorem exponent_slot (s : State) :
    regionSlice (frameArea s) 192 32 = ⟨locals s, 32⟩ := by
  rw [frameArea, stackRegion_slice _ _ _ _ (by decide)]
  rfl

theorem Invocation.saveGrants {base : Word} {s : State} {order : Nat} (call : Invocation base s order) :
    SaveGrants s := by
  refine ⟨by simp [State.spAligned, aligned_mask call.stackAlignment],
    aligned_mask (stackRegion_aligned _ 96 call.stackAlignment (by decide) (by have := call.stackSpace; omega)), ?_⟩
  intro i
  have savedBase : (regionSlice (frameArea s) 272 96).base = s.sp - 96#64 := by rw [save_slot]; rfl
  rw [← savedBase]
  exact caller_region_write _ _ (regionSlice_valid _ _ _ call.frameValid (by change 272 + 96 ≤ 368; decide))
    (fun p member => call.stackWrite p (regionSlice_inside _ _ _ call.frameValid (by change 272 + 96 ≤ 368; decide) p member)) _ _
    (by change 8 * i.val + 8 ≤ 96; have := i.isLt; omega)

theorem Invocation.orderReadable {base : Word} {s : State} {order : Nat} (call : Invocation base s order) :
    s.mem.canRead (s.readReg64 .x0) 8 = true := by
  have membership : orderArea s ∈ fixedRegions base s := by simp [fixedRegions]
  simpa [orderArea] using caller_region_read _ _ (call.validFixed _ membership) (call.sharedRead _ membership)
    0 8 (by change 0 + 8 ≤ 8; decide)

theorem Invocation.canonicalEntry {base : Word} {s : State} {order : Nat} (call : Invocation base s order) :
    (Crypto.HMACSHA256.ARM64.decodedEvents enterCode s).length = 10 ∧
      LinkedExecution (imageAt base) s (Crypto.HMACSHA256.ARM64.decodedEvents enterCode s) (entered s) := by
  have membership : orderArea s ∈ fixedRegions base s := by simp [fixedRegions]
  have valid := call.validFixed _ membership
  have stable : (frameMem s 96).read64 (s.readReg64 .x0) = orderWord s := by
    apply read64_eq_of_cells
    intro i
    have member := caller_region_contains_offset _ valid i.val (by exact i.isLt)
    have away : ¬(regionSlice (frameArea s) 272 96).Contains ((orderArea s).base + BitVec.ofNat 64 i.val) := by
      intro hit
      exact call.stackFixed _ membership _ ⟨regionSlice_inside _ _ _ call.frameValid (by change 272 + 96 ≤ 368; decide) _ hit, member⟩
    have validSave := regionSlice_valid (frameArea s) 272 96 call.frameValid (by change 272 + 96 ≤ 368; decide)
    rw [save_slot] at away validSave
    exact Crypto.HMACSHA256.ARM64.writeWords_outside _ _ _ 12 _
      (Crypto.ARM64.Imported.caller_outside_delta _ validSave _ away)
  have effect := enter_effect s call.saveGrants call.orderReadable stable
  have running : (Crypto.ARM64.Imported.runDecoded enterCode s).status = .Running := by
    rw [effect, (entered_fields s).2.2.1, call.live]
  have place : s.pc = base + BitVec.ofNat 64 0 := by simpa using call.pc
  obtain ⟨events, replay⟩ := Crypto.Poly1305.ARM64.fragment_replay fragment_starts.1 place
    (call.loaded .roots) running
  have count := replay.event_count
  have eventsEqual := Crypto.Poly1305.ARM64.Replay.decoded_events replay
  rw [eventsEqual, effect] at replay
  exact ⟨eventsEqual ▸ count.trans (by rfl),
    replay_linked (routine := Code.roots) replay (Crypto.Poly1305.ARM64.checkStraightLine_permitted fragment_starts.1)⟩

theorem Invocation.entryPath {base : Word} {s : State} {order : Nat} (call : Invocation base s order) :
    ∃ events, events.length = 10 ∧ LinkedExecution (imageAt base) s events (entered s) :=
  ⟨_, call.canonicalEntry⟩

theorem ScopedInvocation.fixedCell {base : Word} {s t : State} {order : Nat}
    (call : ScopedInvocation base s order) {events : List InstructionObservation}
    (path : LinkedExecution (imageAt base) s events t)
    {region : Region} (fixed : region ∈ fixedRegions base s) (p : Word) (member : region.Contains p) :
    t.mem.cells p = s.mem.cells p := by
  apply fixed_after path
  cases permission : writableByte s.mem p
  · rfl
  · rcases call.permissions.write p permission with stack | dest
    · exact (call.stackFixed region fixed p ⟨stack, member⟩).elim
    · exact (call.outputFixed region fixed p ⟨dest, member⟩).elim

end Crypto.Kzg.RootsOfUnity.Qualified.ARM64
