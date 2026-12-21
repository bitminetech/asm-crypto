import Proofs.KzgRecoverCellsAndKzgProofs.X86ProductBind

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Products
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

open Pointwise (Stage Buffers term)
open EthLib.Cryptography.Kzg (CosetEvals)

theorem Ran.store {p : Stage} {j : Site p c s} {ys : Array CosetEvals} (h : Ran j xs log t)
    (b : Bound p l v u s i) (lim : i < 8192) (buf : Buffers l v ys p i (byteView s.mem)) :
    residue (byteView t.mem) (area l v (temp false)).base = encodeValue (term v ys p i lim) ∧
    Impact l v (stack u) (temp false) (byteView s.mem) (byteView t.mem) := by
  have e : Launch l v (stack u) (byteView s.mem) (byteView j.call.cpu.mem) := j.machine.symm ▸ b.entry j.ready
  obtain ⟨src,mul,dst,sp⟩ := j.pointers b
  obtain ⟨x,y,left,right,eq⟩ := (buf.keep b.room e.unchanged).factors lim
  have one : residue (byteView j.call.cpu.mem) (leftRegion j.call.cpu).base = encodeValue x := by
    change residue _ (j.call.cpu.regs.get .rdi) = _
    rw [src]
    exact left
  have two : residue (byteView j.call.cpu.mem) (rightRegion j.call.cpu).base = encodeValue y := by
    change residue _ (j.call.cpu.regs.get .rsi) = _
    rw [mul]
    exact right
  have out : resultRegion j.call.cpu = area l v (temp false) := by
    unfold resultRegion
    rw [dst]
    rfl
  have w := Multiply.written j.call one two
  rw [← h.output,out,eq] at w
  refine ⟨w.1,e.impact (d := 40) (by change _ ≤ 2352;decide) ?_⟩
  have frame : scratchRegion j.call.cpu = Crypto.HMACSHA256.stackRegion (stack u).child 40 := by
    unfold scratchRegion savedBase
    rw [sp]
    rfl
  rw [frame] at w
  exact w.2

#print axioms Ran.store
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Products
