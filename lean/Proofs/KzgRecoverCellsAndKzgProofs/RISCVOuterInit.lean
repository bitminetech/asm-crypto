import Proofs.KzgRecoverCellsAndKzgProofs.RISCVOuterPrime
import Proofs.KzgRecoverCellsAndKzgProofs.RISCVOuterZero

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Factors
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

open Blocks (Context Installed Path)
open Transform (Log)
open EthLib.Cryptography.Kzg (CosetEvals)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.BlsMillerLoop (Stack Unchanged)
open EthLib.Cryptography.Bls (Fr)
open Arena (area Impact)
open Short (Domain Holds polynomial digit value)
open Pipeline (absent)

variable {l : Layout} {v : Input} {c : Context} {s t u r w z : CPU} {xs log tr : Log}
  {ys : List CosetEvals} {i j : Nat} {x : Fr} {p : Array Fr}


open Transfer (Fits Copied)

structure One (c : Context) (s : CPU) : Prop where
  image : Installed c s
  rights : SeedLoop.supply c 4 s

abbrev First (c : Context) (l : Layout) (v : Input) (s : CPU) (xs : Log) (t : CPU) :=
  SeedLoop.Result .one c (literal c) (digit l v 0).base 4 s xs t

theorem StartArgs.cursor (h : StartArgs c l v s) (a : One c s) :
    SeedLoop.Cursor .one c (literal c) (digit l v 0).base 4 s :=
  ⟨h.pc,a.image,h.src,h.dst,by rw [h.count];rfl⟩

structure UnitAt (c : Context) (l : Layout) (v : Input) (s : CPU) : Prop where
  fit : Fits (literal c) (digit l v 0).base 32
  value : residue s.mem (literal c) = encodeValue Fr.one

theorem Primed.init (h : Primed l v u ys s) (unit : UnitAt c l v s) (b : First c l v s xs t) :
    Primed l v u ys t ∧ Holds l v (polynomial v 0) t.mem ∧
    t.pc = c.base + 420#64 := by
  have room := h.data.table.room
  have cp : Copied (literal c) (digit l v 0).base 32 s.mem t.mem := by
    rw [b.data]
    exact Transfer.moved (n := 4) unit.fit _
  have k : Same s t := by
    apply fixed
    obtain ⟨a,d,e,f,g,i,j,o,n⟩ := b.keep
    exact ⟨a,d,e,f,g,i,j,o,n,b.index.1,b.index.2.1,b.index.2.2.1,b.index.2.2.2⟩
  obtain ⟨poly,f⟩ := Short.init room unit.fit unit.value cp
  have core := h.toStateAt.change k.regs trivial f (.inl rfl)
  exact ⟨⟨core,k.limit.trans h.length,k.short.trans h.short,k.missing.trans h.missing⟩,poly,b.pc⟩

attribute [local irreducible] run polynomial

theorem Primed.zero (h : Primed l v u ys s) (d : Holds l v (polynomial v 0) s.mem)
    (pc : s.pc = c.base + 420#64) :
    Head l v u ys 0 (run .zero s) ∧ (run .zero s).pc = c.base + 424#64 := by
  obtain ⟨k,m,pos⟩ := Factors.zero s
  obtain ⟨core,areas⟩ := h.toStateAt.store k _ m
  have room := h.data.table.room
  refine ⟨⟨⟨core,k.limit.trans h.length,?_,k.short.trans h.short,k.missing.trans h.missing⟩,?_⟩,?_⟩
  · rw [index,m,k.sp,Crypto.Kzg.VerifyBlobKzgProofBatch.StackSlots.same];rfl
  · intro j lt
    have size := Short.size (Nat.zero_le (absent v).size)
    have valid := Short.valid (i := j) room (by omega)
    exact (Crypto.Kzg.BatchInverse.scalar_same valid.1 rfl ((areas .short).sub valid.2)).trans (d j lt)
  rw [pos,pc,BitVec.add_assoc];rfl

#print axioms StartArgs.cursor
#print axioms Primed.init
#print axioms Primed.zero
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Factors
