import Proofs.KzgRecoverCellsAndKzgProofs.ARMOuterTrace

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

structure Same (s t : State) : Prop where
  regs : main t = main s
  live : t.status = s.status
  short : t.readReg64 .x28 = s.readReg64 .x28
  iter : t.readReg64 .x26 = s.readReg64 .x26

theorem fixed (k : FactorCall.Keep s t) : Same s t := by
  obtain ⟨a,b,_,_,d,e,f,_,j,_,q,g⟩ := k
  refine ⟨?_,g,q,j⟩
  simp only [main,bank,a,b,d,e,f]

theorem Same.sp (k : Same s t) : t.sp = s.sp := congrArg Prod.fst k.regs

theorem At.move (h : At l v u ys i s) (k : Same s t) (m : t.mem = s.mem) : At l v u ys i t := by
  have core : StateAt l v u ys t := by
    apply h.toStateAt.change (a := .short) k.regs (k.live.trans h.live) _ (.inl rfl)
    rw [m]
    exact ⟨fun _ _ _ _ => rfl⟩
  refine ⟨core,by rw [m];exact h.length,
    k.iter.trans h.iter,k.short.trans h.short⟩

theorem At.change (h : At l v u ys i s) (k : Same s t) {a : Arena.Area}
    (f : Impact l v (stack u) a s.mem t.mem) (ok : a = .short ∨ a = .factor) :
    At l v u ys i t := by
  have r := h.data.table.room

  refine ⟨StateAt.change h.toStateAt k.regs (k.live.trans h.live) f ok,?_,?_,k.short.trans h.short⟩
  · have ne : a ≠ .missing := by rcases ok with rfl|rfl <;> decide
    exact (Crypto.Kzg.BatchInverse.load_same _ (Arena.usable r.space.valid r.ready .missing).valid
      1016 (by change _ ≤ 1024;decide) (f.other r ne)).trans h.length
  · exact k.iter.trans h.iter

#print axioms fixed
#print axioms Same.sp
#print axioms At.move
#print axioms At.change
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Factors
