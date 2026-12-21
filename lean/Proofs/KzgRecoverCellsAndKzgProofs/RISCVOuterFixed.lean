import Proofs.KzgRecoverCellsAndKzgProofs.RISCVOuterTrace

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

structure Same (s t : CPU) : Prop where
  regs : main t = main s
  short : t.reg 24 = s.reg 24
  limit : t.reg 8 = s.reg 8
  missing : t.reg 27 = s.reg 27

theorem fixed (k : FactorCall.Keep s t) : Same s t := by
  obtain ⟨a,b,_,_,d,e,f,_,q,_,ext,m,n⟩ := k
  refine ⟨?_,q,n,m⟩
  simp only [main,bank,a,b,d,e,f,ext]

theorem Same.sp (k : Same s t) : t.reg 2 = s.reg 2 := congrArg Prod.fst k.regs

theorem At.move (h : At l v u ys i s) (k : Same s t) (m : t.mem = s.mem) : At l v u ys i t := by
  have core : StateAt l v u ys t := by
    apply h.toStateAt.change (a := .short) k.regs trivial _ (.inl rfl)
    rw [m]
    exact ⟨fun _ _ _ _ => rfl⟩
  refine ⟨core,k.limit.trans h.length,
    by rw [index,m,k.sp];exact h.iter,k.short.trans h.short,k.missing.trans h.missing⟩

theorem At.change (h : At l v u ys i s) (k : Same s t) {a : Arena.Area}
    (f : Impact l v (stack u) a s.mem t.mem) (ok : a = .short ∨ a = .factor) :
    At l v u ys i t := by
  have r := h.data.table.room

  refine ⟨StateAt.change h.toStateAt k.regs trivial f ok,?_,?_,k.short.trans h.short,k.missing.trans h.missing⟩
  · exact k.limit.trans h.length
  · have ix := h.iter
    rw [index,h.sp] at ix
    rw [index,k.sp,h.sp,localWord r (f.locals r),ix]

#print axioms fixed
#print axioms Same.sp
#print axioms At.move
#print axioms At.change
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Factors
