import Proofs.KzgFk20.Stages
import Proofs.KzgFk20.RISCVPrefix
import Proofs.KzgFk20.PadSpec

import Proofs.KzgProofImpl.RISCVRootBudget
import Proofs.KzgRootsOfUnity.Qualified.RISCVBorrow
namespace Crypto.Kzg.RootsOfUnity.Qualified.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.Baseline (Region BorrowScope EnvironmentAccess)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Kzg.FrInverse (oneWords)
open Crypto.Kzg.FrPow (limb)
open Crypto.Kzg.FrSub (modulusWords)
open Crypto.Kzg.FrMul (negInverse)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.RISCV64.SailPort

structure FkImage (base : Addr) (s : CPU) : Prop where
  code : LinkedCodeLoaded base s.mem
  codeValid : ∀ r, (codeArea base r).Valid
  exec : ∀ r, s.mem.canExec (codeArea base r).base (codeArea base r).bytes = true
  codeAligned : base.toNat % 8 = 0
  poolValid : ∀ r ∈ constants base s, r.Valid
  poolRead : ∀ r ∈ constants base s, ∀ p, r.Contains p → s.mem.canRead p 1 = true
  exponentBytes : ∀ i : Fin 4,
    s.mem.read64 (exponentAddress base + BitVec.ofNat 64 (8 * i.val)) = limb modulusMinusOne i
  tableOne : readLimbs s.mem (oneAddress base) = oneWords
  powerOne : readLimbs s.mem (powerOnePool base).base = oneWords
  radix : (readLimbs s.mem (generatorRadix base).base).value = Crypto.Kzg.FrFromU64.radixSquared
  modulus : readLimbs s.mem (multiplyPool base).base = modulusWords
  inverse : s.mem.read64 ((multiplyPool base).base + 32#64) = BitVec.ofNat 64 negInverse
  literal : s.mem.read64 (s.reg 10#5) = 128#64
  aligned : (s.reg 10#5).toNat % 8 = 0
  fixed : ∀ r ∈ constants base s, ∀ p, r.Contains p → ¬(stackArea s).Contains p ∧ ¬(tableArea s 128).Contains p
  apart : ∀ i p, (codeArea base i).Contains p → ¬(stackArea s).Contains p ∧ ¬(tableArea s 128).Contains p

end Crypto.Kzg.RootsOfUnity.Qualified.RISCV64

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3800000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.RISCV64
open Crypto.RISCV64 (CPU Access Addr)
open Crypto.X25519.Invert.RISCV64 (execute scalar Op observations DataGrants)
open Crypto.Kzg.G1Fft (wordAt)
variable {s t o u : CPU} {c : Pad} {i j k off : Nat}

open Crypto.Baseline (Region)
open EthLib.Cryptography.Kzg (TrustedSetup)
namespace Session
variable {w : Session} {b b' : Bool} {es fs : Events} {e : Nat}
open Crypto.Kzg.BatchInverse (Outside Stack)
variable {op : Site} {v : CPU}

open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64)
open Crypto.ARM64.Imported (caller_region_contains_offset)
variable {st st' : TrustedSetup} {rom : Region → Prop} {m n : Arm64.Memory}

open Crypto.Kzg.G1Fft (pointSlot)
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchInverse (Scratch)
open Crypto.RISCV64.SailPort (RAMWindow)
open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (stackArea tableArea)

abbrev rootBase (w : Session) := receiver w.base .roots

structure RootsSetup (w : Session) (b : Bool) (m : Arm64.Memory) : Prop where
  room : 480 ≤ w.frame.child
  back : (link w.base .roots).toNat % 2 = 0
  image : ∀ u : CPU, w.StableAt m u → u.pc = w.rootBase → u.reg 2#5 = w.frame.low →
    u.reg 10#5 = w.order → u.reg 11#5 = w.req.roots.base →
    Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.FkImage w.rootBase u

theorem IntoRoots.scratch (a : w.IntoRoots b s u es e) (enough : 480 ≤ w.frame.child) :
    Scratch w.frame (stackArea u) := by
  rw [stackArea,Crypto.HMACSHA256.stackRegion,a.stack]
  exact w.layout.good.slice (below := 480) (by decide) enough

theorem IntoRoots.table (a : w.IntoRoots b s u es e) : tableArea u 128 = w.req.roots := by
  rw [tableArea,a.arg1];rfl

structure ToRoots (w : Session) (b : Bool) (st : TrustedSetup) (m : Arm64.Memory)
    (s u : CPU) (es : Events) : Prop where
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

theorem ToRoots.invoke (a : w.ToRoots b st m s u es) : Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.Invocation w.rootBase u 128 := by
  have h := a.launch
  have l := w.layout
  have k := a.setup.image u a.stable h.pc h.stack h.arg0 h.arg1
  have inside (p) (hp : (stackArea u).Contains p) := l.child p ((h.scratch a.setup.room).inside p hp)
  have table (p) (hp : (tableArea u 128).Contains p) := l.valid.roots_inside p (h.table ▸ hp)
  have sep : (stackArea u).Disjoint (tableArea u 128) :=
    fun p hp => l.apart p (.inr (.inl (table p hp.2))) (inside p hp.1)
  have enough := Nat.le_trans a.setup.room l.good.low_room
  refine {
    pc := h.pc
    validOrder := ⟨7,by decide,by decide,rfl⟩
    input := k.literal
    inputAlign := k.aligned
    code := k.code
    codeValid := k.codeValid
    exec := k.exec
    codeAligned := k.codeAligned
    stackSize := by rw [h.stack];exact enough
    stackAlign := by rw [h.stack];exact l.stack
    returnAlign := by rw [h.ret];exact a.setup.back
    tableAlign := by rw [h.arg1];exact l.aligned.roots
    tableValid := by rw [h.table];exact l.valid.roots
    poolValid := k.poolValid
    stackCode := fun i p hp => (k.apart i p hp.2).1 hp.1
    tableCode := fun i p hp => (k.apart i p hp.2).2 hp.1
    stackPool := fun r hr p hp => (k.fixed r hr p hp.2).1 hp.1
    tablePool := fun r hr p hp => (k.fixed r hr p hp.2).2 hp.1
    stackTable := sep
    stackRead := fun p hp => h.ready.read p (.inl (.inr (inside p hp)))
    stackWrite := fun p hp => h.ready.write p (.inr (inside p hp))
    tableRead := fun p hp => h.ready.read p (.inl (.inl (.inr (.inl (table p hp)))))
    tableWrite := fun p hp => h.ready.write p (.inl (.inl (table p hp)))
    poolRead := k.poolRead
    exponentBytes := k.exponentBytes
    tableOne := k.tableOne
    powerOne := k.powerOne
    radix := k.radix
    modulus := k.modulus
    inverse := k.inverse
  }

#print axioms ToRoots.invoke

end Session

end Crypto.Kzg.Fk20.RISCV64
