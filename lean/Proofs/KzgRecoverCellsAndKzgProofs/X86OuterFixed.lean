import Proofs.KzgRecoverCellsAndKzgProofs.X86OuterTrace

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

structure Same (s t : Cpu) : Prop where
  regs : main t = main s
  live : t.ms = s.ms

theorem fixed (k : FactorCall.Keep s t) : Same s t := by
  obtain ⟨a,b,_,_,d,e,f,g⟩ := k
  refine ⟨?_,g⟩
  simp only [main,bank,a,b,d,e,f]

theorem Same.sp (k : Same s t) : t.regs.get .rsp = s.regs.get .rsp := congrArg Prod.fst k.regs

theorem At.move (h : At l v u ys i s) (k : Same s t) (m : t.mem = s.mem) : At l v u ys i t := by
  have core : StateAt l v u ys t := by
    apply h.toStateAt.change (a := .short) k.regs (k.live.trans h.live) _ (.inl rfl)
    rw [m]
    exact ⟨fun _ _ _ _ => rfl⟩
  refine ⟨core,by rw [m,k.sp];exact h.length,
    by rw [index,m,k.sp];exact h.iter⟩

theorem At.change (h : At l v u ys i s) (k : Same s t) {a : Arena.Area}
    (f : Impact l v (stack u) a (byteView s.mem) (byteView t.mem)) (ok : a = .short ∨ a = .factor) :
    At l v u ys i t := by
  have r := h.data.table.room
  have word (off : Address) (lt : off.toNat ≤ 24) :
      t.mem.readSize .q (t.regs.get .rsp + off) = s.mem.readSize .q (s.regs.get .rsp + off) := by
    have loc := FactorCall.location r.space.room off lt
    rw [k.sp,h.sp,Crypto.X86_64.byteView_read64,Crypto.X86_64.byteView_read64]
    exact Crypto.BlsPairingCheck.keep_word (a := (stack u).body + off)
      (fun q hit => f.locals r q (loc.2 q hit)) loc.1
  refine ⟨StateAt.change h.toStateAt k.regs (k.live.trans h.live) f ok,?_,?_⟩
  · exact (word 24#64 (by decide)).trans h.length
  · exact (word 8#64 (by decide)).trans h.iter

#print axioms fixed
#print axioms Same.sp
#print axioms At.move
#print axioms At.change
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Factors
