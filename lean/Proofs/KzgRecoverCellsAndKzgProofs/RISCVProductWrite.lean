import Proofs.KzgRecoverCellsAndKzgProofs.RISCVProductBind

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Products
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

open Pointwise (Stage Buffers term)
open EthLib.Cryptography.Kzg (CosetEvals)

theorem Ran.store {p : Stage} {j : Site p c s} {ys : Array CosetEvals} (h : Ran j xs log t)
    (b : Bound p l v u s i) (lim : i < 8192) (buf : Buffers l v ys p i s.mem) :
    residue t.mem (area l v (temp true)).base = encodeValue (term v ys p i lim) ∧
    Impact l v (stack u) (temp true) s.mem t.mem := by
  have e : Launch l v (stack u) s.mem j.call.cpu.mem := j.machine.symm ▸ b.entry j.ready
  obtain ⟨src,mul,dst,sp⟩ := j.pointers b
  obtain ⟨x,y,left,right,eq⟩ := (buf.keep b.room e.unchanged).factors lim
  have one : residue j.call.cpu.mem (leftRegion j.call.cpu).base = encodeValue x := by
    change residue _ (j.call.cpu.reg 10) = _
    rw [src]
    exact left
  have two : residue j.call.cpu.mem (rightRegion j.call.cpu).base = encodeValue y := by
    change residue _ (j.call.cpu.reg 11) = _
    rw [mul]
    exact right
  have out : resultRegion j.call.cpu = area l v (temp true) := by
    unfold resultRegion
    rw [dst]
    rfl
  have w := Multiply.written j.call one two
  rw [← h.output,out,eq] at w
  refine ⟨w.1,e.impact (d := 80) (by change _ ≤ 2592;decide) ?_⟩
  have frame : stackRegion j.call.cpu = Crypto.HMACSHA256.stackRegion (stack u).child 80 := by
    unfold stackRegion savedStack
    rw [sp]
    rfl
  rw [frame] at w
  exact w.2

#print axioms Ran.store
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Products
