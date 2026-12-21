import Proofs.KzgRecoverCellsAndKzgProofs.ARMProductBind

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Products
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Blocks (Context)
open Transform (Log)
open Crypto.BlsMillerLoop (Stack)
open Crypto.Kzg.BatchInverse (residue Outside)
open Crypto.Kzg.FrInverse (encodeValue)
open EthLib.Cryptography.Bls (Fr)
open Short (Launch value digit temp Changed)
open Arena (area Impact)

variable {l : Layout} {v : Input} {c : Context} {s t u w : State} {xs log : Log} {i : Nat} {x y : Fr}

attribute [local irreducible] args launch target

open Crypto.Kzg.FrMul.ARM64 (leftRegion rightRegion resultRegion)
open Crypto.KzgFrNeg.ARM64 (inputAddr resultAddr)

open Pointwise (Stage Buffers term)
open EthLib.Cryptography.Kzg (CosetEvals)

theorem Ran.store {p : Stage} {j : Site p c s} {ys : Array CosetEvals} (h : Ran j xs log t)
    (b : Bound p l v u s i) (lim : i < 8192) (buf : Buffers l v ys p i s.mem) :
    residue t.mem (area l v (temp false)).base = encodeValue (term v ys p i lim) ∧
    Impact l v (stack u) (temp false) s.mem t.mem := by
  have e : Launch l v (stack u) s.mem j.call.cpu.mem := j.machine.symm ▸ b.entry j.ready
  obtain ⟨src,mul,dst,sp⟩ := j.pointers b
  obtain ⟨x,y,left,right,eq⟩ := (buf.keep b.room e.unchanged).factors lim
  have one : residue j.call.cpu.mem (leftRegion j.call.cpu).base = encodeValue x := by
    change residue _ (j.call.cpu.readReg64 .x0) = _
    rw [src]
    exact left
  have two : residue j.call.cpu.mem (rightRegion j.call.cpu).base = encodeValue y := by
    change residue _ (j.call.cpu.readReg64 .x1) = _
    rw [mul]
    exact right
  have out : resultRegion j.call.cpu = area l v (temp false) := by
    unfold resultRegion
    rw [dst]
    rfl
  have w := Multiply.written j.call one two
  rw [← h.output,out,eq] at w
  refine ⟨w.1,e.impact (d := 0) (by change _ ≤ 2464;decide) ?_⟩
  exact fun q away _ => w.2 q away

#print axioms Ran.store
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Products
