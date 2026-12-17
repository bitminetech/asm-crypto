import Proofs.KzgFk20.Stages
import Proofs.KzgFk20.ARMPrefix
import Proofs.KzgFk20.PadSpec

import Proofs.KzgFk20.ARMRootBudget
import Proofs.KzgRootsOfUnity.Qualified.ARMBorrow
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

structure FkImage (base : Word) (s : State) : Prop where
  loaded : ∀ tag, (imageAt base tag).CodeLoaded s.mem
  sourceAlignment : base.toNat % 8 = 0
  validFixed : ∀ region ∈ fixedRegions base s, region.Valid
  sharedRead : ∀ region ∈ fixedRegions base s, ∀ p, region.Contains p → s.mem.canRead p 1 = true
  exponentBytes : ∀ i : Fin 4,
    s.mem.read64 (exponentAddress base + BitVec.ofNat 64 (8 * i.val)) = limb modulusMinusOne i.val
  oneBytes : readLimbs s.mem (rootOne base).base = oneWords
  powerOneBytes : readLimbs s.mem (Crypto.Kzg.FrPow.ARM64.oneRegion (powerBase base)).base = oneWords
  radixBytes : (readLimbs s.mem (generatorRadix base).base).value = radixSquared
  modulusBytes : readLimbs s.mem (modulusPool base).base = modulusWords
  inverseBytes : s.mem.read64 ((modulusPool base).base + 32#64) = BitVec.ofNat 64 negInverse
  literal : orderWord s = 128#64
  aligned : (s.readReg64 .x0).toNat % 8 = 0
  fixed : ∀ r ∈ fixedRegions base s, ∀ p, r.Contains p → ¬(frameArea s).Contains p ∧ ¬(tableArea s 128).Contains p

end Crypto.Kzg.RootsOfUnity.Qualified.ARM64

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.ARM64
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.Kzg.G1Fft (wordAt)
variable {s t o u : State} {c : Pad} {i j k off : Nat}

open Crypto.Baseline (Region)
open EthLib.Cryptography.Kzg (TrustedSetup)
namespace Session
variable {w : Session} {b b' : Bool} {es fs : Events} {e : Nat}
open Crypto.Kzg.BatchInverse (Outside Stack)
variable {op : Site} {v : State}

open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64)
open Crypto.ARM64.Imported (caller_region_contains_offset)
variable {st st' : TrustedSetup} {rom : Region → Prop} {m n : Arm64.Memory}

open Crypto.Kzg.G1Fft (pointSlot)
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchInverse (Scratch)
open Crypto.Kzg.RootsOfUnity.Qualified.ARM64 (frameArea tableArea)

abbrev rootBase (w : Session) := receiver w.base .roots

structure RootsSetup (w : Session) (b : Bool) (m : Arm64.Memory) : Prop where
  room : 368 ≤ w.frame.child
  back : (link w.base .roots).toNat % 4 = 0
  image : ∀ u : State, w.StableAt m u → u.pc = w.rootBase → u.sp = w.frame.low →
    u.readReg64 .x0 = w.order → u.readReg64 .x1 = w.req.roots.base →
    Crypto.Kzg.RootsOfUnity.Qualified.ARM64.FkImage w.rootBase u

theorem IntoRoots.scratch (a : w.IntoRoots b s u es e) (enough : 368 ≤ w.frame.child) :
    Scratch w.frame (frameArea u) := by
  rw [frameArea,Crypto.HMACSHA256.stackRegion,a.stack]
  exact w.layout.good.slice (below := 368) (by decide) enough

theorem IntoRoots.table (a : w.IntoRoots b s u es e) : tableArea u 128 = w.req.roots := by
  rw [tableArea,a.arg1];rfl

structure ToRoots (w : Session) (b : Bool) (st : TrustedSetup) (m : Arm64.Memory)
    (s u : State) (es : Events) : Prop where
  launch : w.IntoRoots b s u es 128
  stable : w.StableAt m u
  keep : Preserved w.req w.frame (view s) (view u)
  data : Building w.req st m (view u) 128
  setup : w.RootsSetup b m

theorem Padded.enter (a : w.Padded b st m s) (setup : w.RootsSetup b m) :
    w.ToRoots b st m s (w.rootsEntry s) (w.rootsEvents s) := by
  have go := a.here.enter_roots
  obtain ⟨keep,still⟩ := child_preserves w.layout go.store
  exact ⟨go,a.stable.parent go.path keep,keep,a.data.move w.layout.valid (Nat.le_refl 128) still,setup⟩

theorem ToRoots.invoke (a : w.ToRoots b st m s u es) : Crypto.Kzg.RootsOfUnity.Qualified.ARM64.Invocation w.rootBase u 128 := by
  have h := a.launch
  have l := w.layout
  have k := a.setup.image u a.stable h.pc h.stack h.arg0 h.arg1
  have inside (p) (hp : (frameArea u).Contains p) := l.child p ((h.scratch a.setup.room).inside p hp)
  have table (p) (hp : (tableArea u 128).Contains p) := l.valid.roots_inside p (h.table ▸ hp)
  have sep : (frameArea u).Disjoint (tableArea u 128) :=
    fun p hp => l.apart p (.inr (.inl (table p hp.2))) (inside p hp.1)
  have enough := Nat.le_trans a.setup.room l.good.low_room
  refine {
    pc := h.pc
    live := h.live
    validOrder := ⟨7,by decide,by decide,rfl⟩
    orderValue := k.literal
    loaded := k.loaded
    stackSpace := by rw [h.stack];exact enough
    stackAlignment := by rw [h.stack];exact l.stack
    linkAlignment := by rw [h.ret];exact a.setup.back
    inputAlignment := k.aligned
    outputAlignment := by rw [h.table];exact l.aligned.roots
    sourceAlignment := k.sourceAlignment
    destinationValid := by rw [h.table];exact l.valid.roots
    localSeparate := sep
    stackFixed := fun r hr p hp => (k.fixed r hr p hp.2).1 hp.1
    outputFixed := fun r hr p hp => (k.fixed r hr p hp.2).2 hp.1
    validFixed := k.validFixed
    stackRead := fun p hp => h.ready.read p (.inl (.inr (inside p hp)))
    stackWrite := fun p hp => h.ready.write p (.inr (inside p hp))
    tableRead := fun p hp => h.ready.read p (.inl (.inl (.inr (.inl (table p hp)))))
    tableWrite := fun p hp => h.ready.write p (.inl (.inl (table p hp)))
    sharedRead := k.sharedRead
    exponentBytes := k.exponentBytes
    oneBytes := k.oneBytes
    powerOneBytes := k.powerOneBytes
    radixBytes := k.radixBytes
    modulusBytes := k.modulusBytes
    inverseBytes := k.inverseBytes
  }

#print axioms ToRoots.invoke

end Session

end Crypto.Kzg.Fk20.ARM64
