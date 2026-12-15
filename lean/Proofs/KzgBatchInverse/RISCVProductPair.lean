import Proofs.KzgBatchInverse.RISCVFactors

namespace Crypto.Kzg.BatchInverse.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000



open EthLib.Cryptography.Bls (Fr)
namespace Multiply
open Crypto.Kzg.FrMul.RISCV64

def cost : Nat := program.length

private theorem raw {l r : Address} (a : Invocation (receiver l .forward)) (b : Invocation (receiver r .forward))
    (base : l = r)
    (codeA : Loaded (images l) a.cpu.mem) (codeB : Loaded (images r) b.cpu.mem)
    (stack : a.cpu.reg 2#5 = b.cpu.reg 2#5)
    (left : a.cpu.reg 10#5 = b.cpu.reg 10#5)
    (right : a.cpu.reg 11#5 = b.cpu.reg 11#5)
    (dest : a.cpu.reg 12#5 = b.cpu.reg 12#5)
    (link : a.cpu.reg 1#5 = b.cpu.reg 1#5)
    : ∃ es : List (List Access), es.length = cost ∧
      Replay (images l) a.cpu es (Crypto.Poly1305.RISCV64.execute program a.cpu) ∧
      Replay (images r) b.cpu es (Crypto.Poly1305.RISCV64.execute program b.cpu) := by
  subst r
  apply paired a b codeA codeB
  refine ⟨a.pc.trans b.pc.symm,?_⟩
  intro reg hit
  simp only [initialRegisters,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl | rfl
  · exact link
  · exact stack
  · exact left
  · exact right
  · exact dest

theorem Factors.paired {c d : Context} {s t b v : CPU} {i : Nat} {x y : Fr} {k : ProductSite}
    (p : Factors c i k x y s t) (q : Factors d i k x y b v) (same : Public c d) :
    ∃ u w, ∃ es : List (List Access), c.Path t es u ∧ d.Path v es w ∧ es.length = cost ∧
      Multiplied c i k x y s u ∧ Multiplied d i k x y b w := by
  have left : leftRegion t = leftRegion v := by rw [p.left,q.left,same.req,same.stack]
  have right : rightRegion t = rightRegion v := by rw [p.right,q.right,same.req,same.stack]
  have dest : resultRegion t = resultRegion v := by rw [p.dest,q.dest,same.stack]
  have stack : t.reg 2#5 = v.reg 2#5 := p.enter.stack.trans (by rw [same.stack];exact q.enter.stack.symm)
  obtain ⟨es,bound,a,h⟩ := raw (l := c.base) (r := d.base)
    p.invocation q.invocation same.base p.enter.ready.code q.enter.ready.code stack
    (congrArg Region.base left) (congrArg Region.base right) (congrArg Region.base dest)
    (p.enter.link_value.trans (by rw [same.base];exact q.enter.link_value.symm))
  exact ⟨_,_,_,a,h,bound,p.finish a,q.finish h⟩

end Multiply
end Crypto.Kzg.BatchInverse.RISCV64
