import Proofs.KzgQuotientInDomain.ARMAtField
import Proofs.KzgFrAdd.ARMEqual
import Proofs.KzgFrSub.ARMEqual

set_option autoImplicit false
namespace Crypto.Kzg.QuotientInDomain.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

open Crypto.Kzg.BatchInverse (residue)
open EthLib.Cryptography.Bls (Fr)

open Crypto.Kzg.FrSub (modulus modulusWords)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Kzg.FrInverse (encoded_canonical)
open Crypto.Kzg.BatchInverse (Scratch flip_disjoint)

def poolAt (c : Context) := BatchInverse.ARM64.Multiply.address c.inv + BitVec.ofNat 64 FrMul.arm64ModulusOffset
def pool (c : Context) : Region := ⟨poolAt c,40⟩

variable {c : Context} {s : State} {i : Nat} {op : Field} {x y : Fr}

theorem pool_fixed (h : Ready c s) : Fixed c (pool c) :=
  ⟨h.tables.constantsValid,h.tables.poolAway,h.apart.pool⟩

theorem small_pool (h : Ready c s) : Fixed c ⟨poolAt c,32⟩ := by
  have a := pool_fixed h
  have sub : ∀ p, Region.Contains ⟨poolAt c,32⟩ p → (pool c).Contains p :=
    fun p hp => ⟨hp.1,lt_of_lt_of_le hp.2 (Nat.add_le_add_left (by decide : 32 ≤ 40) _)⟩
  exact ⟨le_trans (Nat.add_le_add_left (by decide : 32 ≤ 40) _) a.valid,
    fun p x => a.away p ⟨x.1,sub p x.2⟩,fun p x y => a.frozen p x (sub p y)⟩

theorem pool_read (h : Ready c s) (q : Address) (hit : Region.Contains ⟨poolAt c,32⟩ q) :
    s.mem.canRead q 1 = true :=
  h.tables.readConstants q ⟨hit.1,lt_of_lt_of_le hit.2 (Nat.add_le_add_left (by decide : 32 ≤ 40) _)⟩

theorem sub_pool (c : Context) : c.sub + BitVec.ofNat 64 FrSub.arm64ModulusOffset = poolAt c := by
  rw [poolAt,c.target]
  unfold Context.sub Context.mul receiver
  rw [BitVec.add_assoc,BitVec.add_assoc]
  rfl

def subtraction (h : AtField c s i op) (pc : s.pc = c.sub)
    (a : Inputs c.req c.frame i op (view s) x y) : FrSub.ARM64.Invocation c.sub := by
  have ready := h.ready
  have u := h.blocks
  have left := (h.inputs a).1
  have right := (h.inputs a).2
  have m := small_pool ready
  have l : residue (view s) (s.readReg64 .x0) < modulus := left.symm ▸ encoded_canonical x
  have r : residue (view s) (s.readReg64 .x1) < modulus := right.symm ▸ encoded_canonical y
  refine ⟨s,pc,h.live,ready.subCode,ready.subtraction.valid,h.aligned,by rw [h.ret];exact ready.link_aligned _,
    u.z.aligned,u.x.aligned,u.y.aligned,?_,
    ⟨u.x.valid,fun p hp => ready.read p (u.x.readable p hp)⟩,
    ⟨u.y.valid,fun p hp => ready.read p (u.y.readable p hp)⟩,?_,?_,u.z.valid,
    ready.subtraction.frozen.output ready.subtraction.away u.z,?_,
    fun p hp => ready.write p (u.z.writable p hp).symm,u.first,u.second,l,r⟩
  all_goals simp only [FrSub.ARM64.modulusRegion,sub_pool]
  · exact ready.tables.constantsAligned
  · exact ⟨m.valid,pool_read ready⟩
  · exact ready.tables.constantsValue
  · exact m.frozen.output m.away u.z

theorem add_pool (c : Context) : c.add + BitVec.ofNat 64 FrAdd.arm64ModulusOffset = poolAt c := by
  rw [poolAt,c.target]
  unfold Context.add Context.mul receiver
  rw [BitVec.add_assoc,BitVec.add_assoc]
  rfl

def addition (h : AtField c s i op) (pc : s.pc = c.add)
    (a : Inputs c.req c.frame i op (view s) x y) : FrAdd.ARM64.Invocation c.add := by
  have ready := h.ready
  have u := h.blocks
  have left := (h.inputs a).1
  have right := (h.inputs a).2
  have m := small_pool ready
  have l : residue (view s) (s.readReg64 .x0) < modulus := left.symm ▸ encoded_canonical x
  have r : residue (view s) (s.readReg64 .x1) < modulus := right.symm ▸ encoded_canonical y
  refine ⟨s,pc,h.live,ready.addCode,ready.addition.valid,h.aligned,by rw [h.ret];exact ready.link_aligned _,
    u.z.aligned,u.x.aligned,u.y.aligned,?_,
    ⟨u.x.valid,fun p hp => ready.read p (u.x.readable p hp)⟩,
    ⟨u.y.valid,fun p hp => ready.read p (u.y.readable p hp)⟩,?_,?_,u.z.valid,
    ready.addition.frozen.output ready.addition.away u.z,?_,
    fun p hp => ready.write p (u.z.writable p hp).symm,u.first,u.second,l,r⟩
  all_goals simp only [FrAdd.ARM64.modulusRegion,add_pool]
  · exact ready.tables.constantsAligned
  · exact ⟨m.valid,pool_read ready⟩
  · exact ready.tables.constantsValue
  · exact m.frozen.output m.away u.z

end Crypto.Kzg.QuotientInDomain.ARM64
