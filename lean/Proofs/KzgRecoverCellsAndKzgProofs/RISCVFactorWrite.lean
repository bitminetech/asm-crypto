import Proofs.KzgRecoverCellsAndKzgProofs.RISCVFactorPointers

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.FactorCall
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

open Blocks (Context)
open Transform (Log)
open Crypto.BlsMillerLoop (Stack)
open Crypto.Kzg.BatchInverse (residue Outside)
open Crypto.Kzg.FrInverse (encodeValue)
open EthLib.Cryptography.Bls (Fr)
open Short (Launch value digit temp Changed)
open Arena (area Impact)

variable {l : Layout} {v : Input} {c : Context} {s t u w : CPU} {xs log : Log} {i : Nat} {x y : Fr}

attribute [local irreducible] args launch target

open Crypto.Kzg.FrMul.RISCV64 (leftRegion rightRegion resultRegion savedStack stackRegion)
open Crypto.KzgFrNeg.RISCV64 (inputAddr resultAddr)

theorem Product.Ran.store {zero : Bool} {j : Product.Site zero c s} (h : Product.Ran j xs log t)
    (b : Bound l v u s i) (last : zero = true → i = 0) (lim : i ≤ 64)
    (left : value l v s.mem i = encodeValue x)
    (right : residue s.mem (area l v .factor).base = encodeValue y) :
    residue t.mem (area l v (temp true)).base = encodeValue (x*y) ∧
    Impact l v (stack u) (temp true) s.mem t.mem := by
  have e : Launch l v (stack u) s.mem j.call.cpu.mem := j.machine.symm ▸ b.entry j.ready
  obtain ⟨src,mul,dst,sp⟩ := j.pointers b last
  have one : residue j.call.cpu.mem (leftRegion j.call.cpu).base = encodeValue x := by
    change residue _ (j.call.cpu.reg 10) = _
    rw [src]
    exact (e.digit lim).trans left
  have two : residue j.call.cpu.mem (rightRegion j.call.cpu).base = encodeValue y := by
    change residue _ (j.call.cpu.reg 11) = _
    rw [mul]
    exact (e.scalar (a := .factor) rfl).trans right
  have out : resultRegion j.call.cpu = area l v (temp true) := by
    unfold resultRegion
    rw [dst]
    rfl
  have w := Multiply.written j.call one two
  rw [← h.output,out] at w
  refine ⟨w.1,e.impact (d := 80) (by change _ ≤ 2592;decide) ?_⟩
  have frame : stackRegion j.call.cpu = Crypto.HMACSHA256.stackRegion (stack u).child 80 := by
    unfold stackRegion savedStack
    rw [sp]
    rfl
  rw [frame] at w
  exact w.2

theorem Minus.Ran.store {j : Minus.Site c s} (h : Minus.Ran j xs log t)
    (b : Bound l v u s i) (hi : 0 < i) (lim : i ≤ 64)
    (left : value l v s.mem (i-1) = encodeValue x)
    (right : residue s.mem (area l v (temp true)).base = encodeValue y) :
    value l v t.mem i = encodeValue (x-y) ∧ Changed l v (stack u) i s.mem t.mem := by
  have e : Launch l v (stack u) s.mem j.call.cpu.mem := j.machine.symm ▸ b.entry j.ready
  obtain ⟨src,mul,dst⟩ := j.pointers b hi
  have one : residue j.call.cpu.mem (j.call.cpu.reg 10) = encodeValue x := by
    rw [src]
    exact (e.digit (by omega)).trans left
  have two : residue j.call.cpu.mem (j.call.cpu.reg 11) = encodeValue y := by
    rw [mul]
    exact (e.scalar (Short.temp_width l v true)).trans right
  have w := Subtract.written j.call one two
  rw [← h.output,dst] at w
  exact ⟨w.1,e.changed lim w.2⟩

theorem Constant.Ran.store {j : Constant.Site c s} (h : Constant.Ran j xs log t)
    (b : Bound l v u s 0)
    (left : residue s.mem (area l v (temp true)).base = encodeValue x) :
    value l v t.mem 0 = encodeValue (-x) ∧ Changed l v (stack u) 0 s.mem t.mem := by
  have e : Launch l v (stack u) s.mem j.call.cpu.mem := j.machine.symm ▸ b.entry j.ready
  obtain ⟨src,dst⟩ := j.pointers b
  have one : residue j.call.cpu.mem (inputAddr j.call.cpu) = encodeValue x := by
    change residue _ (j.call.cpu.reg 10) = _
    rw [src]
    exact (e.scalar (Short.temp_width l v true)).trans left
  have w := Negate.written j.call one
  change j.call.cpu.reg 11#5 = _ at dst
  unfold resultAddr at w
  rw [← h.output,dst] at w
  exact ⟨w.1,e.changed (by decide) w.2⟩

#print axioms Product.Ran.store
#print axioms Minus.Ran.store
#print axioms Constant.Ran.store
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.FactorCall
