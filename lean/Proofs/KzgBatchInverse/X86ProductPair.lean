import Proofs.KzgBatchInverse.X86Factors

namespace Crypto.Kzg.BatchInverse.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000



open EthLib.Cryptography.Bls (Fr)
namespace Multiply
open Crypto.Kzg.FrMul.X86_64

def cost : Nat := program.length

private theorem raw {l r : Address} {fa fb : Bool} (a : Invocation (receiver fa l .forward)) (b : Invocation (receiver fb r .forward))
    (base : l = r) (feature : fa = fb)
    (stack : a.cpu.regs.get .rsp = b.cpu.regs.get .rsp)
    (left : a.cpu.regs.get .rdi = b.cpu.regs.get .rdi)
    (right : a.cpu.regs.get .rsi = b.cpu.regs.get .rsi)
    (dest : a.cpu.regs.get .rdx = b.cpu.regs.get .rdx)
    : ∃ es : List (Event), es.length = cost ∧
      Walk fa l a.authority a.cpu es (Crypto.ChaCha20.X86_64.execute program a.cpu) ∧
      Walk fb r b.authority b.cpu es (Crypto.ChaCha20.X86_64.execute program b.cpu) := by
  subst r
  subst fb
  exact paired a b ⟨stack,dest,left,right⟩

theorem Factors.paired {c d : Context} {s t b v : Cpu} {i : Nat} {x y : Fr} {k : ProductSite}
    (p : Factors c i k x y s t) (q : Factors d i k x y b v) (same : Public c d) :
    ∃ u w, ∃ es : List (Event), c.Path t es u ∧ d.Path v es w ∧ es.length = cost ∧
      Multiplied c i k x y s u ∧ Multiplied d i k x y b w := by
  have left : leftRegion t = leftRegion v := by rw [p.left,q.left,same.req,same.stack]
  have right : rightRegion t = rightRegion v := by rw [p.right,q.right,same.req,same.stack]
  have dest : resultRegion t = resultRegion v := by rw [p.dest,q.dest,same.stack]
  have stack : t.regs.get .rsp = v.regs.get .rsp := p.enter.stack.trans (by rw [same.stack];exact q.enter.stack.symm)
  obtain ⟨es,bound,a,h⟩ := raw (l := c.base) (r := d.base) (fa := c.adx) (fb := d.adx)
    p.invocation q.invocation same.base same.adx stack
    (congrArg Region.base left) (congrArg Region.base right) (congrArg Region.base dest)
  exact ⟨_,_,_,a,h,bound,p.finish a,q.finish h⟩

end Multiply
end Crypto.Kzg.BatchInverse.X86_64
