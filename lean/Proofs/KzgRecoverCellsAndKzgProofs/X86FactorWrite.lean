import Proofs.KzgRecoverCellsAndKzgProofs.X86FactorPointers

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

open Crypto.Kzg.FrMul.X86_64 (leftRegion rightRegion resultRegion savedBase scratchRegion)
open Crypto.KzgFrNeg.X86_64 (inputAddr resultAddr)

theorem Product.Ran.store {zero : Bool} {j : Product.Site zero c s} (h : Product.Ran j xs log t)
    (b : Bound l v u s i) (last : zero = true → i = 0) (lim : i ≤ 64)
    (left : value l v (byteView s.mem) i = encodeValue x)
    (right : residue (byteView s.mem) (area l v .factor).base = encodeValue y) :
    residue (byteView t.mem) (area l v (temp false)).base = encodeValue (x*y) ∧
    Impact l v (stack u) (temp false) (byteView s.mem) (byteView t.mem) := by
  have e : Launch l v (stack u) (byteView s.mem) (byteView j.call.cpu.mem) := j.machine.symm ▸ b.entry j.ready
  obtain ⟨src,mul,dst,sp⟩ := j.pointers b last
  have one : residue (byteView j.call.cpu.mem) (leftRegion j.call.cpu).base = encodeValue x := by
    change residue _ (j.call.cpu.regs.get .rdi) = _
    rw [src]
    exact (e.digit lim).trans left
  have two : residue (byteView j.call.cpu.mem) (rightRegion j.call.cpu).base = encodeValue y := by
    change residue _ (j.call.cpu.regs.get .rsi) = _
    rw [mul]
    exact (e.scalar (a := .factor) rfl).trans right
  have out : resultRegion j.call.cpu = area l v (temp false) := by
    unfold resultRegion
    rw [dst]
    rfl
  have w := Multiply.written j.call one two
  rw [← h.output,out] at w
  refine ⟨w.1,e.impact (d := 40) (by change _ ≤ 2352;decide) ?_⟩
  have frame : scratchRegion j.call.cpu = Crypto.HMACSHA256.stackRegion (stack u).child 40 := by
    unfold scratchRegion savedBase
    rw [sp]
    rfl
  rw [frame] at w
  exact w.2

theorem Minus.Ran.store {j : Minus.Site c s} (h : Minus.Ran j xs log t)
    (b : Bound l v u s i) (hi : 0 < i) (lim : i ≤ 64)
    (left : value l v (byteView s.mem) (i-1) = encodeValue x)
    (right : residue (byteView s.mem) (area l v (temp false)).base = encodeValue y) :
    value l v (byteView t.mem) i = encodeValue (x-y) ∧ Changed l v (stack u) i (byteView s.mem) (byteView t.mem) := by
  have e : Launch l v (stack u) (byteView s.mem) (byteView j.call.cpu.mem) := j.machine.symm ▸ b.entry j.ready
  obtain ⟨src,mul,dst⟩ := j.pointers b hi
  have one : residue (byteView j.call.cpu.mem) (j.call.cpu.regs.get .rdi) = encodeValue x := by
    rw [src]
    exact (e.digit (by omega)).trans left
  have two : residue (byteView j.call.cpu.mem) (j.call.cpu.regs.get .rsi) = encodeValue y := by
    rw [mul]
    exact (e.scalar (Short.temp_width l v false)).trans right
  have w := Subtract.written j.call one two
  rw [← h.output,dst] at w
  exact ⟨w.1,e.changed lim w.2⟩

theorem Constant.Ran.store {j : Constant.Site c s} (h : Constant.Ran j xs log t)
    (b : Bound l v u s 0)
    (left : residue (byteView s.mem) (area l v (temp false)).base = encodeValue x) :
    value l v (byteView t.mem) 0 = encodeValue (-x) ∧ Changed l v (stack u) 0 (byteView s.mem) (byteView t.mem) := by
  have e : Launch l v (stack u) (byteView s.mem) (byteView j.call.cpu.mem) := j.machine.symm ▸ b.entry j.ready
  obtain ⟨src,dst⟩ := j.pointers b
  have one : residue (byteView j.call.cpu.mem) (inputAddr j.call.cpu) = encodeValue x := by
    change residue _ (j.call.cpu.regs.get .rdi) = _
    rw [src]
    exact (e.scalar (Short.temp_width l v false)).trans left
  have w := Negate.written j.call one
  unfold resultAddr at w
  rw [← h.output,dst] at w
  exact ⟨w.1,e.changed (by decide) w.2⟩

#print axioms Product.Ran.store
#print axioms Minus.Ran.store
#print axioms Constant.Ran.store
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.FactorCall
