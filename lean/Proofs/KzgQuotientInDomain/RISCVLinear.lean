import Proofs.KzgQuotientInDomain.RISCVAtField
import Proofs.KzgFrAdd.RISCVEqual
import Proofs.KzgFrSub.RISCVEqual

set_option autoImplicit false
namespace Crypto.Kzg.QuotientInDomain.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

open Crypto.Kzg.BatchInverse (residue)
open EthLib.Cryptography.Bls (Fr)

open Crypto.Kzg.FrSub (modulus modulusWords)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Kzg.FrInverse (encoded_canonical)
open Crypto.Kzg.BatchInverse (Scratch flip_disjoint)

def poolAt (c : Context) := BatchInverse.RISCV64.Multiply.address c.inv + BitVec.ofNat 64 FrMul.riscvModulusOffset
def pool (c : Context) : Region := ⟨poolAt c,40⟩

variable {c : Context} {s : CPU} {i : Nat} {op : Field} {x y : Fr}

theorem pool_fixed (h : Ready c s) : Fixed c (pool c) :=
  ⟨h.tables.poolExtent,h.tables.poolAway,h.apart.pool⟩

theorem small_pool (h : Ready c s) : Fixed c ⟨poolAt c,32⟩ := by
  have a := pool_fixed h
  have sub : ∀ p, Region.Contains ⟨poolAt c,32⟩ p → (pool c).Contains p :=
    fun p hp => ⟨hp.1,lt_of_lt_of_le hp.2 (Nat.add_le_add_left (by decide : 32 ≤ 40) _)⟩
  exact ⟨le_trans (Nat.add_le_add_left (by decide : 32 ≤ 40) _) a.valid,
    fun p x => a.away p ⟨x.1,sub p x.2⟩,fun p x y => a.frozen p x (sub p y)⟩

theorem pool_read (h : Ready c s) (q : Address) (hit : Region.Contains ⟨poolAt c,32⟩ q) :
    s.mem.canRead q 1 = true :=
  h.tables.poolRead q ⟨hit.1,lt_of_lt_of_le hit.2 (Nat.add_le_add_left (by decide : 32 ≤ 40) _)⟩

private theorem even_add (p q : Address) (hp : p.toNat % 2 = 0) (hq : q.toNat % 2 = 0) :
    (p + q).toNat % 2 = 0 := by
  rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64),Nat.add_mod,hp,hq]

theorem sub_pool (c : Context) : c.sub + BitVec.ofNat 64 FrSub.riscvModulusOffset = poolAt c := by
  rw [poolAt,c.target]
  unfold Context.sub Context.mul receiver
  rw [BitVec.add_assoc,BitVec.add_assoc]
  rfl

def subtraction (h : AtField c s i op) (pc : s.pc = c.sub)
    (a : Inputs c.req c.frame i op (view s) x y) : FrSub.RISCV64.Invocation c.sub := by
  have ready := h.ready
  have u := h.blocks
  have left := (h.inputs a).1
  have right := (h.inputs a).2
  have m := small_pool ready
  have l : residue (view s) (s.reg 10#5) < modulus := left.symm ▸ encoded_canonical x
  have r : residue (view s) (s.reg 11#5) < modulus := right.symm ▸ encoded_canonical y
  refine ⟨s,pc,(fun i hi => ready.code.bytes .sub i hi),?_,by rw [h.stack];exact ready.layout.stack,
    by rw [h.ret];exact ready.link_aligned op.site,u.z.aligned,u.x.aligned,u.y.aligned,?_,
    ready.subtraction.valid,u.z.valid,ready.subtraction.frozen.output ready.subtraction.away u.z,?_,
    ⟨u.x.valid,fun p hp => ready.read p (u.x.readable p hp)⟩,
    ⟨u.y.valid,fun p hp => ready.read p (u.y.readable p hp)⟩,?_,?_,ready.subExec,
    fun p hp => ready.write p (u.z.writable p hp).symm,u.first,u.second,ready.subSuffix,l,r⟩
  · exact even_add c.base (BitVec.ofInt 64 Image.riscvSubDelta) ready.exec.align (by decide +kernel)
  all_goals simp only [FrSub.RISCV64.modulusRegion,FrSub.RISCV64.constantAddr,sub_pool]
  · exact ready.tables.poolAligned
  · exact m.frozen.output m.away u.z
  · exact ⟨m.valid,pool_read ready⟩
  · exact ready.tables.modulusMatch

theorem add_pool (c : Context) : c.add + BitVec.ofNat 64 FrAdd.riscvModulusOffset = poolAt c := by
  rw [poolAt,c.target]
  unfold Context.add Context.mul receiver
  rw [BitVec.add_assoc,BitVec.add_assoc]
  rfl

def addition (h : AtField c s i op) (pc : s.pc = c.add)
    (a : Inputs c.req c.frame i op (view s) x y) : FrAdd.RISCV64.Invocation c.add := by
  have ready := h.ready
  have u := h.blocks
  have left := (h.inputs a).1
  have right := (h.inputs a).2
  have m := small_pool ready
  have l : residue (view s) (s.reg 10#5) < modulus := left.symm ▸ encoded_canonical x
  have r : residue (view s) (s.reg 11#5) < modulus := right.symm ▸ encoded_canonical y
  refine ⟨s,pc,(fun i hi => ready.code.bytes .add i hi),?_,by rw [h.stack];exact ready.layout.stack,
    by rw [h.ret];exact ready.link_aligned op.site,u.z.aligned,u.x.aligned,u.y.aligned,?_,
    ready.addition.valid,u.z.valid,ready.addition.frozen.output ready.addition.away u.z,?_,
    ⟨u.x.valid,fun p hp => ready.read p (u.x.readable p hp)⟩,
    ⟨u.y.valid,fun p hp => ready.read p (u.y.readable p hp)⟩,?_,?_,ready.addExec,
    fun p hp => ready.write p (u.z.writable p hp).symm,u.first,u.second,ready.addSuffix,l,r⟩
  · exact even_add c.base (BitVec.ofInt 64 Image.riscvAddDelta) ready.exec.align (by decide +kernel)
  all_goals simp only [FrAdd.RISCV64.modulusRegion,FrAdd.RISCV64.constantAddr,add_pool]
  · exact ready.tables.poolAligned
  · exact m.frozen.output m.away u.z
  · exact ⟨m.valid,pool_read ready⟩
  · exact ready.tables.modulusMatch

end Crypto.Kzg.QuotientInDomain.RISCV64
