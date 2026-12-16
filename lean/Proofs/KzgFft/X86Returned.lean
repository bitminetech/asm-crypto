import Proofs.KzgFft.X86MulCall
import Proofs.KzgFft.X86Composite
import Proofs.KzgFrAdd.X86Equal
import Proofs.KzgFrSub.X86Equal
import Proofs.KzgBatchInverse.X86Composite
import Proofs.KzgQuotientInDomain.X86Leaf
import Proofs.KzgFft.LeafResult

namespace Crypto.Kzg.Fft.X86_64
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)

set_option maxHeartbeats 2000000
set_option maxRecDepth 22000

abbrev view (s : Cpu) := Crypto.X86_64.byteView s.mem

structure ChildReturn (s t : Cpu) : Prop where
  pc : t.rip = s.mem.readSize .q (s.regs.get .rsp)
  stack : t.regs.get .rsp = s.regs.get .rsp + 8#64
  live : t.ms = none
  dest : t.regs.get .rbx = s.regs.get .rbx
  source : t.regs.get .rbp = s.regs.get .rbp
  count : t.regs.get .r12 = s.regs.get .r12
  index : t.regs.get .r13 = s.regs.get .r13
  input : t.regs.get .r14 = s.regs.get .r14
  output : t.regs.get .r15 = s.regs.get .r15

namespace Multiply
open Crypto.Kzg.FrMul.X86_64

theorem returned {base : Address} (c : Invocation base) :
    ChildReturn c.cpu (execute program c.cpu) := by
  have h := native_result c.cpu base c.inputs c.stackExtent c.resultExtent c.stackResult c.returnCanonical
  exact ⟨h.returns,h.stack,h.live,h.rbx,h.rbp,h.r12,h.r13,h.r14,h.r15⟩

end Multiply

namespace Add
open Crypto.Kzg.FrAdd.X86_64
open Crypto.Kzg.FrAdd.X86_64.Quotient

theorem answer_correct {base : Address} (c : Invocation base) :
    ChildReturn c.cpu (run c.cpu) ∧
    LeafResult FrAdd.referenceBytes (view c.cpu) (view (run c.cpu))
      (c.cpu.regs.get .rdi) (c.cpu.regs.get .rsi) (c.cpu.regs.get .rdx) := by
  obtain ⟨mem,live,pc,sp,_,saved⟩ := nativeEffect c
  refine ⟨⟨pc,sp,live,saved .rbx (by decide),saved .rbp (by decide),saved .r12 (by decide),
    saved .r13 (by decide),saved .r14 (by decide),saved .r15 (by decide)⟩,?_⟩
  exact leafResult c.resultExtent _ mem
    (FrAdd.residues_reference _ _ c.valid c.rightValid)

end Add

namespace Sub
open Crypto.Kzg.FrSub.X86_64
open Crypto.Kzg.FrSub.X86_64.Quotient

theorem answer_correct {base : Address} (c : Invocation base) :
    ChildReturn c.cpu (run c.cpu) ∧
    LeafResult FrSub.referenceBytes (view c.cpu) (view (run c.cpu))
      (c.cpu.regs.get .rdi) (c.cpu.regs.get .rsi) (c.cpu.regs.get .rdx) := by
  obtain ⟨mem,live,pc,sp,_,saved⟩ := nativeEffect c
  refine ⟨⟨pc,sp,live,saved .rbx (by decide),saved .rbp (by decide),saved .r12 (by decide),
    saved .r13 (by decide),saved .r14 (by decide),saved .r15 (by decide)⟩,?_⟩
  exact leafResult c.resultExtent _ mem
    (FrSub.residues_reference _ _ c.valid c.rightValid)

end Sub

end Crypto.Kzg.Fft.X86_64
