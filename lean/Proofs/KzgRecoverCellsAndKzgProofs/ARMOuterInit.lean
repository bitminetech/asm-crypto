import Proofs.KzgRecoverCellsAndKzgProofs.ARMOuterPrime
import Proofs.KzgRecoverCellsAndKzgProofs.ARMOuterZero

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Factors
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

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

variable {l : Layout} {v : Input} {c : Context} {s t u r w z : State} {xs log tr : Log}
  {ys : List CosetEvals} {i j : Nat} {x : Fr} {p : Array Fr}


open Transfer (Fits Copied)

abbrev One (c : Context) (s : State) := Permit c .one s

abbrev First (c : Context) (l : Layout) (v : Input) (s : State) (xs : Log) (t : State) :=
  Copy .one c (literal c) (digit l v 0).base s xs t

structure UnitAt (c : Context) (l : Layout) (v : Input) (s : State) : Prop where
  fit : Fits (literal c) (digit l v 0).base 32
  value : residue s.mem (literal c) = encodeValue Fr.one

theorem Primed.init (h : Primed l v u ys s) (unit : UnitAt c l v s) (b : First c l v s xs t) :
    Primed l v u ys t ∧ Holds l v (polynomial v 0) t.mem ∧
    t.pc = c.base + 452#64 := by
  have room := h.data.table.room
  have cp := copied b unit.fit
  have k := fixed (keep b)
  obtain ⟨poly,f⟩ := Short.init room unit.fit unit.value cp
  have core := h.toStateAt.change k.regs (k.live.trans h.live) f (.inl rfl)
  refine ⟨⟨core,?_,k.short.trans h.short⟩,poly,b.pc⟩
  exact (Crypto.Kzg.BatchInverse.load_same _ (Arena.usable room.space.valid room.ready .missing).valid
    1016 (by change _ ≤ 1024;decide) (f.other room (by decide))).trans h.length

attribute [local irreducible] run polynomial

theorem Primed.zero (h : Primed l v u ys s) (d : Holds l v (polynomial v 0) s.mem)
    (pc : s.pc = c.base + 452#64) :
    Head l v u ys 0 (run .zero s) ∧ (run .zero s).pc = c.base + 456#64 := by
  obtain ⟨regs,live,m,ptr,ix,pos⟩ := Factors.zero s
  have core : StateAt l v u ys (run .zero s) := by
    apply h.toStateAt.change (a := .short) regs (live.trans h.live) _ (.inl rfl)
    rw [m]
    exact ⟨fun _ _ _ _ => rfl⟩
  refine ⟨⟨⟨core,by rw [m];exact h.length,ix,ptr.trans h.short⟩,by rw [m];exact d⟩,?_⟩
  rw [pos,pc,BitVec.add_assoc];rfl

#print axioms Primed.init
#print axioms Primed.zero
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Factors
