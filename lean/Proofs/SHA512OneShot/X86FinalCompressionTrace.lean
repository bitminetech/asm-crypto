import Proofs.SHA512OneShot.X86FinalDispatchTrace

namespace Crypto.SHA512OneShot.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Reference.SHA512Block (Block)

structure FinalCompressionEntry (base : Val) (s u : Cpu) : Prop where
  pc : u.rip = base + 672#64
  stack : u.regs.get .rsp = s.regs.get .rsp - 336#64
  context : hashAddress u = s.regs.get .rsp - 264#64
  buffer : u.regs.get .rsi = s.regs.get .rsp - 192#64

theorem FinalCompressionEntry.publicMatch {base s t u v}
    (a : FinalCompressionEntry base s u) (b : FinalCompressionEntry base t v)
    (sp : s.regs.get .rsp = t.regs.get .rsp) : CompressionPublicMatch u v :=
  ⟨⟨a.pc.trans b.pc.symm, a.stack.trans (by rw [sp, b.stack]), a.buffer.trans (by rw [sp, b.buffer])⟩,
    a.context.trans (by change _ = hashAddress v; rw [sp, b.context])⟩

theorem finalCompression_entry {base s t u disp} (view : FinalCallView t u disp)
    (target : t.rip + 16#64 + disp = base + 672#64)
    (stack : t.regs.get .rsp = s.regs.get .rsp - 328#64)
    (ctx : t.regs.get .rbx = s.regs.get .rsp - 264#64)
    (buf : t.regs.get .r12 = s.regs.get .rsp - 192#64) : FinalCompressionEntry base s u :=
  ⟨view.cursor.trans target, view.stack.trans (by rw [stack, BitVec.sub_sub]; rfl), view.hash.trans ctx,
    view.buffer.trans buf⟩

set_option maxRecDepth 8192 in
theorem finalCompression_trace {base s t m n extentS extentT a b u v}
    (left : CallerEntry base s m extentS a) (right : CallerEntry base t n extentT b)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (bs bt : Block)
    (gateS : FinalCompressionEntry base s u) (gateT : FinalCompressionEntry base t v)
    (inputS : CompressorInput u [bs]) (inputT : CompressorInput v [bt])
    (textS : loaded blockImage (base + 672#64) u) (textT : loaded blockImage (base + 672#64) v) :
    ∃ es, LinkedReplay base (logicalAuthority base s m extentS) u es (runCompressor 1 u) ∧
      LinkedReplay base (logicalAuthority base t n extentT) v es (runCompressor 1 v) ∧ es.length ≤ 10040 :=
  singleCompressor_trace bs bt (frameOneBlockPlacement left bs inputS gateS.pc gateS.stack gateS.context gateS.buffer textS)
    (frameOneBlockPlacement right bt inputT gateT.pc gateT.stack gateT.context gateT.buffer textT)
    inputS inputT (gateS.publicMatch gateT sp)

end Crypto.SHA512OneShot.X86_64
