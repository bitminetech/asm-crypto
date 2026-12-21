import Proofs.KzgRecoverCellsAndKzgProofs.X86FactorBind

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.FactorCall
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Blocks (Context)
open Transform (Log)
open Crypto.BlsMillerLoop (Stack)
open Crypto.Kzg.BatchInverse (residue Outside)
open Crypto.Kzg.FrInverse (encodeValue)
open EthLib.Cryptography.Bls (Fr)
open Short (Launch value digit temp Changed)
open Arena (area Impact)
open Crypto.X86_64 (byteView)

variable {l : Layout} {v : Input} {c : Context} {s t u w : Cpu} {xs log : Log} {i : Nat} {x y : Fr}

attribute [local irreducible] args launch target

theorem Product.Site.pointers {zero : Bool} (j : Product.Site zero c s)
    (b : Bound l v u s i) (last : zero = true → i = 0) :
    j.call.cpu.regs.get .rdi = (digit l v i).base ∧
    j.call.cpu.regs.get .rsi = (area l v .factor).base ∧
    j.call.cpu.regs.get .rdx = (area l v (temp false)).base ∧
    j.call.cpu.regs.get .rsp = (stack u).child := by
  rw [j.machine]
  obtain ⟨sp,a,d,e,_⟩ := j.ready.fields
  have dst := e (by cases zero <;> intro h <;> contradiction)
  refine ⟨?_,?_,?_,?_⟩
  · cases zero
    · exact a.trans b.digit
    · have z := last rfl
      subst i
      exact a.trans b.first
  · cases zero
    · exact d.trans b.factor
    · exact d.trans b.root
  · cases zero <;> exact dst.trans b.tmp
  · rw [sp,b.sp]
    rfl

theorem Minus.Site.pointers (j : Minus.Site c s) (b : Bound l v u s i) (hi : 0 < i) :
    j.call.cpu.regs.get .rdi = (digit l v (i-1)).base ∧
    j.call.cpu.regs.get .rsi = (area l v (temp false)).base ∧
    j.call.cpu.regs.get .rdx = (digit l v i).base := by
  rw [j.machine]
  obtain ⟨_,a,d,e,_⟩ := j.ready.fields
  exact ⟨a.trans ((congrArg (· - 32#64) b.digit).trans (Short.prior l v hi)),d.trans b.tmp,
    (e (by intro h; contradiction)).trans b.digit⟩

theorem Constant.Site.pointers (j : Constant.Site c s) (b : Bound l v u s 0) :
    j.call.cpu.regs.get .rdi = (area l v (temp false)).base ∧ j.call.cpu.regs.get .rsi = (digit l v 0).base := by
  rw [j.machine]
  obtain ⟨_,a,d,_⟩ := j.ready.fields
  exact ⟨a.trans b.tmp,d.trans b.first⟩

#print axioms Product.Site.pointers
#print axioms Minus.Site.pointers
#print axioms Constant.Site.pointers
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.FactorCall
