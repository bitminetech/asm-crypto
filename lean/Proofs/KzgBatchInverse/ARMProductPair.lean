import Proofs.KzgBatchInverse.ARMFactors

namespace Crypto.Kzg.BatchInverse.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000



open EthLib.Cryptography.Bls (Fr)
namespace Multiply
open Crypto.Kzg.FrMul.ARM64

def cost : Nat := 219

private theorem raw {l r : Address} (a : Invocation (mulBase l)) (b : Invocation (mulBase r))
    (base : l = r)
    (stack : a.cpu.sp = b.cpu.sp)
    (left : a.cpu.readReg64 .x0 = b.cpu.readReg64 .x0)
    (right : a.cpu.readReg64 .x1 = b.cpu.readReg64 .x1)
    (dest : a.cpu.readReg64 .x2 = b.cpu.readReg64 .x2)
    (link : a.cpu.readReg64 .lr = b.cpu.readReg64 .lr)
    : ∃ es : List (InstructionObservation), es.length = cost ∧
      LinkedExecution (imageAt l) a.cpu es (Crypto.Kzg.FrMul.ARM64.execute a.cpu) ∧
      LinkedExecution (imageAt r) b.cpu es (Crypto.Kzg.FrMul.ARM64.execute b.cpu) := by
  subst r
  exact paired a b stack left right dest link

theorem Factors.paired {c d : Context} {s t b v : State} {i : Nat} {x y : Fr} {k : ProductSite}
    (p : Factors c i k x y s t) (q : Factors d i k x y b v) (same : Public c d) :
    ∃ u w, ∃ es : List (InstructionObservation), c.Path t es u ∧ d.Path v es w ∧ es.length = cost ∧
      Multiplied c i k x y s u ∧ Multiplied d i k x y b w := by
  have left : leftRegion t = leftRegion v := by rw [p.left,q.left,same.req,same.stack]
  have right : rightRegion t = rightRegion v := by rw [p.right,q.right,same.req,same.stack]
  have dest : resultRegion t = resultRegion v := by rw [p.dest,q.dest,same.stack]
  have stack : t.sp = v.sp := p.enter.stack.trans (by rw [same.stack];exact q.enter.stack.symm)
  obtain ⟨es,bound,a,h⟩ := raw (l := c.base) (r := d.base)
    p.invocation q.invocation same.base stack
    (congrArg Region.base left) (congrArg Region.base right) (congrArg Region.base dest)
    (p.enter.link_value.trans (by rw [same.base];exact q.enter.link_value.symm))
  exact ⟨_,_,_,a,h,bound,p.finish a,q.finish h⟩

end Multiply
end Crypto.Kzg.BatchInverse.ARM64
