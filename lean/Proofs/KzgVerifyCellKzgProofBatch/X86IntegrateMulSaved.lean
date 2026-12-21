import Proofs.KzgVerifyCellKzgProofBatch.X86IntegrateMul

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 1300000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Integrate
open Blocks (Context Installed)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

open EthLib.Cryptography.Kzg (CosetEvals)
variable {es : Array CosetEvals}
variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : Cpu}

open Crypto.Kzg.G1Lincomb.X86_64 (Events)
open EthLib.Cryptography.Bls (Fr)
variable {j : Nat} {sum coeff : Array Fr}

open Crypto.Kzg.FrMul.X86_64 (Invocation leftRegion rightRegion resultRegion scratchRegion)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.Kzg.FrInverse (encodeValue)
attribute [local irreducible] product mulEntry

open VerifyBlobKzgProofBatch.X86_64.Multiply (out)
attribute [local irreducible] multiplied mulBase


private theorem mul_regs (z : Cpu) (c : Context) :
    let w := Calls.entered (call c.adx .mul) c.base z
    w.regs.get .rbx = z.regs.get .rbx ∧ w.regs.get .rbp = z.regs.get .rbp ∧
    w.regs.get .r12 = z.regs.get .r12 ∧ w.regs.get .r13 = z.regs.get .r13 ∧
    w.regs.get .r14 = z.regs.get .r14 ∧ w.regs.get .r15 = z.regs.get .r15 := by
  simp (config := {decide := true}) [Calls.entered,Regs.get_set_ne]

private theorem keep_call (c : Context) (s z t : Cpu) (prior : Arrays.Keep s z)
    (live : s.ms = none) (sp : t.regs.get .rsp = s.regs.get .rsp)
    (ret : BatchInverse.X86_64.ChildReturn (Calls.entered (call c.adx .mul) c.base z) t) :
    Arrays.Keep s t := by
  obtain ⟨a,b,d,e,f,g⟩ := mul_regs z c
  obtain ⟨_,sa,sb,sd,se,sf,sg,_⟩ := prior
  exact ⟨sp,ret.dest.trans (a.trans sa),ret.source.trans (b.trans sb),
    ret.count.trans (d.trans sd),ret.index.trans (e.trans se),ret.input.trans (f.trans sf),
    ret.output.trans (g.trans sg),ret.live.trans live.symm⟩

theorem MulSite.saved (h : MulSite c l v p y es u i j sum coeff s)
    {log : Events} (ran : VerifyBlobKzgProofBatch.X86_64.Multiply.Run h.child log) :
    Arrays.Keep s (multiplied c s) := by
  have ret := ran.returned
  rw [h.machine] at ret
  have prior := h.factor.ready.1
  have sp : (multiplied c s).regs.get .rsp = s.regs.get .rsp :=
    (h.returned ran).2.trans h.factor.tick.bank.sp.symm
  refine keep_call c s (product s) _ prior h.factor.tick.live sp ?_
  unfold multiplied mulEntry launch
  unfold mulEntry launch at ret
  exact ret

#print axioms MulSite.saved
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Integrate
