import Proofs.SHA512OneShot.X86ExtraCompressionTrace
import Proofs.SHA512OneShot.X86NativeReturnTrace

namespace Crypto.SHA512OneShot.X86_64

open X86
open Crypto.SHA512Block.X86_64 (wrapperImage finalImage blockImage)
open Crypto.Reference.SHA512Digest (messageBlocks)

set_option maxRecDepth 8192 in
theorem callerPrepared_trace {base s t m n extentS extentT a b}
    (left : CallerEntry base s m extentS a) (right : CallerEntry base t n extentT b)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (source : s.regs.get .rdi = t.regs.get .rdi)
    (offset : m.offset = n.offset) (size : m.bytes.size = n.bytes.size) :
    ∃ es, LinkedReplay base (logicalAuthority base s m extentS) s es (callerPreparedLength s m) ∧
      LinkedReplay base (logicalAuthority base t n extentT) t es (callerPreparedLength t n) ∧
      es.length ≤ 10008 * (messageBlocks m.bytes.data).length + 14650 := by
  obtain ⟨_, p, q, pLen⟩ := callerFinalize_trace left right sp source offset size
  have fa := codeAuthority left finalImage 400 (by decide +kernel)
  have fb := codeAuthority right finalImage 400 (by decide +kernel)
  have ca := codeAuthority left blockImage 672 (by decide +kernel)
  have cb := codeAuthority right blockImage 672 (by decide +kernel)
  obtain ⟨_, padA, padB, padLen⟩ := callerPad_trace left right sp size
    (p.keepsText left.image.finish fa) (q.keepsText right.image.finish fb)
  have x := p.append padA
  have y := q.append padB
  obtain ⟨_, finishA, finishB, extraLen⟩ := callerExtra_trace left right sp size
    (x.keepsText left.image.finish fa) (y.keepsText right.image.finish fb)
    (x.keepsText left.image.compress ca) (y.keepsText right.image.compress cb)
  exact ⟨_, x.append finishA, y.append finishB, by simp only [List.length_append]; omega⟩

set_option maxRecDepth 8192 in
theorem callerReturned_trace {base s t m n extentS extentT a b}
    (left : CallerEntry base s m extentS a) (right : CallerEntry base t n extentT b)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (source : s.regs.get .rdi = t.regs.get .rdi)
    (dst : s.regs.get .rsi = t.regs.get .rsi) (offset : m.offset = n.offset) (size : m.bytes.size = n.bytes.size) :
    ∃ es, LinkedReplay base (logicalAuthority base s m extentS) s es (callerReturned s m) ∧
      LinkedReplay base (logicalAuthority base t n extentT) t es (callerReturned t n) ∧
      es.length ≤ 10008 * (messageBlocks m.bytes.data).length + 24770 := by
  obtain ⟨_, p, q, priorLen⟩ := callerPrepared_trace left right sp source offset size
  have fa := codeAuthority left finalImage 400 (by decide +kernel)
  have fb := codeAuthority right finalImage 400 (by decide +kernel)
  have ca := codeAuthority left blockImage 672 (by decide +kernel)
  have cb := codeAuthority right blockImage 672 (by decide +kernel)
  have wa : Crypto.Poly1305.X86_64.CodeAuthority wrapperImage base (logicalAuthority base s m extentS) := by
    simpa using codeAuthority left wrapperImage 0 (by decide +kernel)
  have wb : Crypto.Poly1305.X86_64.CodeAuthority wrapperImage base (logicalAuthority base t n extentT) := by
    simpa using codeAuthority right wrapperImage 0 (by decide +kernel)
  obtain ⟨_, lastA, lastB, lastLen⟩ := callerLastCompression_trace left right sp dst
    (p.keepsText left.image.finish fa) (q.keepsText right.image.finish fb)
    (p.keepsText left.image.compress ca) (q.keepsText right.image.compress cb)
  have x := p.append lastA
  have y := q.append lastB
  obtain ⟨_, retA, retB, retLen⟩ := callerReturn_trace left right sp
    (x.keepsText left.image.finish fa) (y.keepsText right.image.finish fb)
    (x.keepsText left.image.wrapper wa) (y.keepsText right.image.wrapper wb)
  exact ⟨_, x.append retA, y.append retB, by simp only [List.length_append]; omega⟩

end Crypto.SHA512OneShot.X86_64
