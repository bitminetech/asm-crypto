import Proofs.KzgVerifyCellKzgProofBatch.X86CombinationSite

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 5600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Combination
open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord leaWord load_word_effect lea_word_effect)
open Crypto.Kzg.Challenge.X86_64 (move_imm_d)
open VerifyBlobKzgProofBatch.X86_64.LinearArgs (store arrange prepared)
open Blocks (Context Installed)
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

variable {c : Context} {k : Linear} {s t : Cpu} {v : Input} {l : Layout} {a : Values}

open Crypto.Kzg.G1Lincomb.X86_64 (Rom Events)
open Linear (Header)
open EthLib.Cryptography.Kzg (KZGCommitment CosetEvals KZGProof)

variable {rom : Rom} {u w : Cpu} {z : Header} {log : Events}
    {cs : Array KZGCommitment} {es : Array CosetEvals} {ps : Array KZGProof}

attribute [local irreducible] args

theorem Site.returned (j : Site c rom k l v a z u s) (h : Child.Run j.child log t) :
    t.rip = CellRoutine.link 5 (call k) c.base ∧ t.regs.get .rsp = s.regs.get .rsp ∧ t.ms = none := by
  obtain ⟨atStack,_,link⟩ := j.setup.launched
  have ret := h.returned
  refine ⟨ret.pc.trans link,?_,ret.live⟩
  have restore : (launch c k s).regs.get .rsp + 8#64 = s.regs.get .rsp := by
    rw [atStack,j.setup.sp]
    bv_omega
  exact ret.stack.trans restore

private theorem call_regs (k : Linear) (c : Context) (m : Cpu) :
    let r := Calls.entered (call k) c.base m
    r.regs.get .rbx = m.regs.get .rbx ∧ r.regs.get .rbp = m.regs.get .rbp ∧
    r.regs.get .r12 = m.regs.get .r12 ∧ r.regs.get .r13 = m.regs.get .r13 ∧
    r.regs.get .r14 = m.regs.get .r14 ∧ r.regs.get .r15 = m.regs.get .r15 := by
  simp (config := {decide := true}) [Calls.entered,Regs.get_set_ne]

theorem Site.saved (j : Site c rom k l v a z u s) (h : Child.Run j.child log t) :
    Arrays.Keep s t := by
  have ret := h.returned
  have prior := (effect k s j.setup.start.live).1
  obtain ⟨a0,a1,a2,a3,a4,a5⟩ := call_regs k c (args k s)
  obtain ⟨_,b0,b1,b2,b3,b4,b5,_⟩ := prior
  exact ⟨(j.returned h).2.1,(ret.saved 0).trans (a0.trans b0),
    (ret.saved 1).trans (a1.trans b1),
    (ret.saved 2).trans (a2.trans b2),
    (ret.saved 3).trans (a3.trans b3),
    (ret.saved 4).trans (a4.trans b4),
    (ret.saved 5).trans (a5.trans b5),
    ret.live.trans j.setup.start.live.symm⟩

#print axioms Site.returned
#print axioms Site.saved
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Combination
