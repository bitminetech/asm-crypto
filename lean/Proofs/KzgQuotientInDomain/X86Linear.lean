import Proofs.KzgQuotientInDomain.X86AtField
import Proofs.KzgFrAdd.X86Equal
import Proofs.KzgFrSub.X86Equal

set_option autoImplicit false
namespace Crypto.Kzg.QuotientInDomain.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

open Crypto.Kzg.BatchInverse (residue)
open EthLib.Cryptography.Bls (Fr)

open Crypto.Kzg.FrSub (modulus modulusWords)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open Crypto.Kzg.FrInverse (encoded_canonical)
open Crypto.Kzg.BatchInverse (Scratch flip_disjoint)

def poolAt (c : Context) := BatchInverse.X86_64.Multiply.address c.inv + BitVec.ofNat 64 FrMul.x86ModulusOffset
def pool (c : Context) : Region := ⟨poolAt c,40⟩

variable {c : Context} {s : Cpu} {i : Nat} {op : Field} {x y : Fr}

theorem pool_fixed (h : Ready c s) : Fixed c (pool c) :=
  ⟨h.tables.poolExtent,h.tables.poolAway,h.apart.pool⟩

theorem small_pool (h : Ready c s) : Fixed c ⟨poolAt c,32⟩ := by
  have a := pool_fixed h
  have sub : ∀ p, Region.Contains ⟨poolAt c,32⟩ p → (pool c).Contains p :=
    fun p hp => ⟨hp.1,lt_of_lt_of_le hp.2 (Nat.add_le_add_left (by decide : 32 ≤ 40) _)⟩
  exact ⟨le_trans (Nat.add_le_add_left (by decide : 32 ≤ 40) _) a.valid,
    fun p x => a.away p ⟨x.1,sub p x.2⟩,fun p x y => a.frozen p x (sub p y)⟩

theorem pool_read (h : Ready c s) (q : Address) (hit : Region.Contains ⟨poolAt c,32⟩ q) :
    canonical q = true ∧ c.auth.readable q :=
  h.tables.poolRead q ⟨hit.1,lt_of_lt_of_le hit.2 (Nat.add_le_add_left (by decide : 32 ≤ 40) _)⟩

open Crypto.Kzg.FrMul.X86_64 (pack_words wordsAt correctionConstants constantWord)
open Crypto.P256.ModAdd (Words B)

private theorem unique (a b : Words) (e : a.value = b.value) : a = b := by
  cases a
  cases b
  simp only [Words.value,B,Nat.reducePow] at e
  congr 1 <;> apply BitVec.eq_of_toNat_eq <;> omega

theorem pool_match (h : Ready c s) : readLimbs s.mem (poolAt c) = modulusWords := by
  apply unique
  rw [FrSub.modulus_words_value,← pack_words]
  have same : wordsAt s.mem (poolAt c) =
      correctionConstants s (BatchInverse.X86_64.Multiply.address c.inv) := by
    simp only [wordsAt,poolAt,correctionConstants,constantWord,BitVec.ofNat_add,BitVec.add_assoc,BitVec.add_zero]
  rw [same]
  exact h.tables.modulusMatches

private theorem code_access {bytes : List (Array UInt8)} {base : Address} {len : Nat}
    (h : CodeAuthority bytes base c.auth) (size : len = Crypto.Keccak256.byteLength bytes)
    (p : Address) (hit : Region.Contains ⟨base,len⟩ p) : canonical p = true ∧ c.auth.executable p := by
  change base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + len at hit
  have bound : (p - base).toNat < Crypto.Keccak256.byteLength bytes := by
    rw [BitVec.toNat_sub]
    have := p.isLt
    omega
  have ok := h.code _ bound
  rw [Crypto.ARM64.Imported.address_reconstruct] at ok
  exact ok

theorem sub_pool (c : Context) : c.sub + BitVec.ofNat 64 FrSub.x86ModulusOffset = poolAt c := by
  rw [poolAt,c.target]
  unfold Context.sub Context.mul receiver
  rw [BitVec.add_assoc,BitVec.add_assoc]
  cases h : c.adx <;> rfl

def subtraction (h : AtField c s i op) (pc : s.rip = c.sub)
    (a : Inputs c.req c.frame i op (view s) x y) : FrSub.X86_64.Invocation c.sub := by
  have ready := h.ready
  have u := h.blocks
  have left := (h.inputs a).1
  have right := (h.inputs a).2
  have m := small_pool ready
  have l : residue (view s) (s.regs.get .rdi) < modulus := left.symm ▸ encoded_canonical x
  have r : residue (view s) (s.regs.get .rsi) < modulus := right.symm ▸ encoded_canonical y
  have linkSlot : Scratch c.frame ⟨s.regs.get .rsp,8⟩ := by
    rw [h.stack]
    exact Scratch.link ready.layout.good (by change 8 ≤ 400;decide)
  refine ⟨s,c.auth,pc,ready.subCode,h.live,?_,u.z.aligned,u.x.aligned,u.y.aligned,?_,
    ready.subtraction.valid,?_,?_,l,r,linkSlot.valid,u.z.valid,u.x.valid,u.y.valid,
    ready.subtraction.frozen.output ready.subtraction.away u.z,?_,flip_disjoint (u.z.avoid linkSlot),
    code_access (c := c) (len := 100) ready.subRights (by decide +kernel),?_,
    fun p hp => ready.read p (.inr (linkSlot.area ready.layout.good p hp)),
    fun p hp => ready.read p (u.x.readable p hp),fun p hp => ready.read p (u.y.readable p hp),
    fun p hp => ready.write p (u.z.writable p hp).symm,u.first,u.second,ready.rights.separate⟩
  · rw [FrSub.X86_64.stackAddr,h.stack];exact ready.layout.link_aligned
  · rw [FrSub.X86_64.stackAddr,h.ret];exact h.canonicalPC
  all_goals simp only [FrSub.X86_64.constantRegion,sub_pool]
  · exact m.valid
  · exact pool_match ready
  · exact m.frozen.output m.away u.z
  · exact pool_read ready

theorem add_pool (c : Context) : c.add + BitVec.ofNat 64 FrAdd.x86ModulusOffset = poolAt c := by
  rw [poolAt,c.target]
  unfold Context.add Context.mul receiver
  rw [BitVec.add_assoc,BitVec.add_assoc]
  cases h : c.adx <;> rfl

def addition (h : AtField c s i op) (pc : s.rip = c.add)
    (a : Inputs c.req c.frame i op (view s) x y) : FrAdd.X86_64.Invocation c.add := by
  have ready := h.ready
  have u := h.blocks
  have left := (h.inputs a).1
  have right := (h.inputs a).2
  have m := small_pool ready
  have l : residue (view s) (s.regs.get .rdi) < modulus := left.symm ▸ encoded_canonical x
  have r : residue (view s) (s.regs.get .rsi) < modulus := right.symm ▸ encoded_canonical y
  have linkSlot : Scratch c.frame ⟨s.regs.get .rsp,8⟩ := by
    rw [h.stack]
    exact Scratch.link ready.layout.good (by change 8 ≤ 400;decide)
  refine ⟨s,c.auth,pc,ready.addCode,h.live,?_,u.z.aligned,u.x.aligned,u.y.aligned,?_,
    ready.addition.valid,?_,?_,l,r,linkSlot.valid,u.z.valid,u.x.valid,u.y.valid,
    ready.addition.frozen.output ready.addition.away u.z,?_,flip_disjoint (u.z.avoid linkSlot),
    code_access (c := c) (len := 104) ready.addRights (by decide +kernel),?_,
    fun p hp => ready.read p (.inr (linkSlot.area ready.layout.good p hp)),
    fun p hp => ready.read p (u.x.readable p hp),fun p hp => ready.read p (u.y.readable p hp),
    fun p hp => ready.write p (u.z.writable p hp).symm,u.first,u.second,ready.rights.separate⟩
  · rw [FrAdd.X86_64.stackAddr,h.stack];exact ready.layout.link_aligned
  · rw [FrAdd.X86_64.stackAddr,h.ret];exact h.canonicalPC
  all_goals simp only [FrAdd.X86_64.constantRegion,add_pool]
  · exact m.valid
  · exact pool_match ready
  · exact m.frozen.output m.away u.z
  · exact pool_read ready

end Crypto.Kzg.QuotientInDomain.X86_64
