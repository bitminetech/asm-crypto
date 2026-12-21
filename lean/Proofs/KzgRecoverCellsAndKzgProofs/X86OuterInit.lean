import Proofs.KzgRecoverCellsAndKzgProofs.X86OuterPrime
import Proofs.KzgRecoverCellsAndKzgProofs.X86OuterZero

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Factors
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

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
open Crypto.X86_64 (byteView)

variable {l : Layout} {v : Input} {c : Context} {s t u r w z : Cpu} {xs log tr : Log}
  {ys : List CosetEvals} {i j : Nat} {x : Fr} {p : Array Fr}


open Transfer (Fits Copied)

abbrev One (c : Context) (s : Cpu) := Permit c .one s

abbrev First (c : Context) (l : Layout) (v : Input) (s : Cpu) (xs : Log) (t : Cpu) :=
  Copy .one c (literal c) (digit l v 0).base s xs t

structure UnitAt (c : Context) (l : Layout) (v : Input) (s : Cpu) : Prop where
  fit : Fits (literal c) (digit l v 0).base 32
  value : residue (byteView s.mem) (literal c) = encodeValue Fr.one

theorem Primed.init (h : Primed l v u ys s) (unit : UnitAt c l v s) (b : First c l v s xs t) :
    Primed l v u ys t ∧ Holds l v (polynomial v 0) (byteView t.mem) ∧
    t.rip = c.base + 473#64 := by
  have room := h.data.table.room
  have cp := copied b unit.fit
  have k := fixed (keep b)
  obtain ⟨poly,f⟩ := Short.init room unit.fit unit.value cp
  have core := h.toStateAt.change k.regs (k.live.trans h.live) f (.inl rfl)
  refine ⟨⟨core,?_⟩,poly,b.pc⟩
  have loc := FactorCall.location room.space.room 24#64 (by decide)
  rw [k.sp,h.sp,Crypto.X86_64.byteView_read64]
  have eq := h.length
  rw [h.sp,Crypto.X86_64.byteView_read64] at eq
  exact (Crypto.BlsPairingCheck.keep_word (a := (stack u).body + 24#64)
    (fun q hit => f.locals room q (loc.2 q hit)) loc.1).trans eq

attribute [local irreducible] run polynomial

theorem Primed.zero (h : Primed l v u ys s) (d : Holds l v (polynomial v 0) (byteView s.mem))
    (pc : s.rip = c.base + 473#64) :
    Head l v u ys 0 (run .zero s) ∧ (run .zero s).rip = c.base + 482#64 := by
  obtain ⟨k,m,pos⟩ := Factors.zero s h.live
  obtain ⟨core,areas⟩ := h.toStateAt.store k 8 (by decide) _ m
  have room := h.data.table.room
  refine ⟨⟨⟨core,?_,?_⟩,?_⟩,?_⟩
  · rw [m,k.sp,Crypto.X86_64.byteView_read64,Crypto.X86_64.byteView_write64,
      Crypto.Kzg.VerifyBlobKzgProofBatch.StackSlots.other _ _ 8#64 24#64 _ (by decide +kernel),
      ← Crypto.X86_64.byteView_read64];exact h.length
  · rw [index,m,k.sp,Crypto.X86_64.read64_write64];rfl
  · intro j lt
    have size := Short.size (Nat.zero_le (absent v).size)
    have valid := Short.valid (i := j) room (by omega)
    exact (Crypto.Kzg.BatchInverse.scalar_same valid.1 rfl ((areas .short).sub valid.2)).trans (d j lt)
  rw [pos,pc,BitVec.add_assoc];rfl

#print axioms Primed.init
#print axioms Primed.zero
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Factors
