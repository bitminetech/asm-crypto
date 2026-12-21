import Proofs.KzgVerifyCellKzgProofBatch.X86PowerFrame

import Proofs.KzgVerifyBlobKzgProofBatch.X86WeightRegisters

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Powers
open Blocks (Context Installed)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.VerifyCellKzgProofBatch.Powers (Progress cell shifted previous field)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open EthLib.Cryptography.Bls (Fr)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

open Crypto.Kzg.FrMul.X86_64 (Invocation leftRegion rightRegion resultRegion stackRegion scratchRegion linkRegion)
open VerifyBlobKzgProofBatch.X86_64.WeightStage (MulAccess)
open VerifyBlobKzgProofBatch.X86_64.Multiply (Log Run out cost pair)
open VerifyBlobKzgProofBatch (power)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.Kzg.FrInverse (encodeValue)

variable {u : Cpu} {c : Context} {l : Layout} {v : Input} {k : Stack} {p : Prefix} {x : Fr} {i : Nat} {s t : Cpu}

attribute [local irreducible] args tested launch result

private theorem entered (z : Cpu) (c : Context) :
    let w := Calls.entered call c.base z
    w.regs.get .rbx = z.regs.get .rbx ∧ w.regs.get .rbp = z.regs.get .rbp ∧
    w.regs.get .r12 = z.regs.get .r12 ∧ w.regs.get .r13 = z.regs.get .r13 ∧
    w.regs.get .r14 = z.regs.get .r14 ∧ w.regs.get .r15 = z.regs.get .r15 := by
  simp (config := {decide := true}) [Calls.entered,Regs.get_set_ne]

theorem Site.saved (h : Site c l v u p x i s) {es : Log} (ran : Run h.child es) :
    Arrays.Keep s (result c s) ∧ Rows.index (result c s) = Rows.index s := by
  have ret := ran.returned
  rw [h.machine] at ret
  have prior := h.visit.ready.1
  have eq := h.visit.bank.room.localWord h.localFrame 104 (by decide)
  have sp : (result c s).regs.get .rsp = s.regs.get .rsp :=
    (h.returned ran).2.trans h.visit.cursor.bank.sp.symm
  refine ⟨?_,?_⟩
  · obtain ⟨a,b,d,e,f,g⟩ := entered (args (tested s)) c
    obtain ⟨_,sa,sb,sd,se,sf,sg,_⟩ := prior
    unfold result at sp ⊢
    unfold launch at *
    exact ⟨sp,ret.dest.trans (a.trans sa),ret.source.trans (b.trans sb),
      ret.count.trans (d.trans sd),ret.index.trans (e.trans se),ret.input.trans (f.trans sf),
      ret.output.trans (g.trans sg),ret.live.trans h.visit.cursor.live.symm⟩
  · rw [Rows.index,Rows.index,Rows.addr,Rows.addr,sp,h.visit.cursor.bank.sp,byteView_read64,byteView_read64]
    exact eq

theorem Site.bank (h : Site c l v u p x i s) {es : Log} (ran : Run h.child es) :
    Bank l v (stack u) p (result c s) :=
  h.visit.cursor.bank.transfer (h.saved ran).1 h.localFrame

#print axioms Site.saved
#print axioms Site.bank
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Powers
