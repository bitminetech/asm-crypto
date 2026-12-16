import Proofs.KzgFft.ARMMulCall
import Proofs.KzgFft.ARMLinked
import Proofs.KzgFrAdd.ARMEqual
import Proofs.KzgFrSub.ARMEqual
import Proofs.KzgBatchInverse.ARMComposite
import Proofs.KzgQuotientInDomain.ARMLeaf
import Proofs.KzgFft.LeafResult

namespace Crypto.Kzg.Fft.ARM64
open Crypto.Baseline (Address)
open Arm64 (State)
open Crypto.AES128CTR.ARM64 (RegisterFrame nativeSaved decoded_register_frame)

set_option maxHeartbeats 2000000
set_option maxRecDepth 22000

abbrev view (s : State) := s.mem

structure ChildReturn (s t : State) : Prop where
  pc : t.pc = s.readReg64 .lr
  stack : t.sp = s.sp
  live : t.status = .Running
  dest : t.readReg64 .x19 = s.readReg64 .x19
  source : t.readReg64 .x20 = s.readReg64 .x20
  count : t.readReg64 .x21 = s.readReg64 .x21
  index : t.readReg64 .x22 = s.readReg64 .x22
  input : t.readReg64 .x23 = s.readReg64 .x23
  output : t.readReg64 .x24 = s.readReg64 .x24
  inverse : t.readReg64 .x25 = s.readReg64 .x25
  cursor : t.readReg64 .x26 = s.readReg64 .x26
  root : t.readReg64 .x27 = s.readReg64 .x27

namespace Multiply
open Crypto.Kzg.BatchInverse.ARM64.Multiply (operands)
open Crypto.Kzg.FrMul.ARM64

theorem returned {base : Address} (c : Invocation base) :
    ChildReturn c.cpu (execute c.cpu) := by
  obtain ⟨_,_,_,pc,live,_⟩ := serial_effect c.cpu (operands c)
  have saved : RegisterFrame nativeSaved c.cpu (execute c.cpu) :=
    decoded_register_frame nativeSaved code c.cpu (by decide +kernel)
  exact ⟨pc,stack_preserved _,live.trans c.live,
    saved.regs 19#5 (by decide),saved.regs 20#5 (by decide),saved.regs 21#5 (by decide),
    saved.regs 22#5 (by decide),saved.regs 23#5 (by decide),saved.regs 24#5 (by decide),
    saved.regs 25#5 (by decide),saved.regs 26#5 (by decide),saved.regs 27#5 (by decide)⟩

end Multiply

namespace Add
open Crypto.Kzg.FrAdd.ARM64
open Crypto.Kzg.FrAdd.ARM64.Quotient

theorem answer_correct {base : Address} (c : Invocation base) :
    ChildReturn c.cpu (execute c.cpu) ∧
    LeafResult FrAdd.referenceBytes (view c.cpu) (view (execute c.cpu))
      (c.cpu.readReg64 .x0) (c.cpu.readReg64 .x1) (c.cpu.readReg64 .x2) := by
  obtain ⟨mem,live,pc,sp,_⟩ := serial_result c
  have saved := serial_registers c.cpu
  refine ⟨⟨pc,sp,live.trans c.live,
    saved.regs 19#5 (by decide),
    saved.regs 20#5 (by decide),
    saved.regs 21#5 (by decide),
    saved.regs 22#5 (by decide),
    saved.regs 23#5 (by decide),
    saved.regs 24#5 (by decide),
    saved.regs 25#5 (by decide),
    saved.regs 26#5 (by decide),
    saved.regs 27#5 (by decide)⟩,?_⟩
  exact leafResult c.resultValid _ mem
    (FrAdd.residues_reference _ _ c.leftBound c.rightBound)

end Add

namespace Sub
open Crypto.Kzg.FrSub.ARM64
open Crypto.Kzg.FrSub.ARM64.Quotient

theorem answer_correct {base : Address} (c : Invocation base) :
    ChildReturn c.cpu (execute c.cpu) ∧
    LeafResult FrSub.referenceBytes (view c.cpu) (view (execute c.cpu))
      (c.cpu.readReg64 .x0) (c.cpu.readReg64 .x1) (c.cpu.readReg64 .x2) := by
  obtain ⟨mem,live,pc,sp,_⟩ := serial_result c
  have saved := serial_registers c.cpu
  refine ⟨⟨pc,sp,live.trans c.live,
    saved.regs 19#5 (by decide),
    saved.regs 20#5 (by decide),
    saved.regs 21#5 (by decide),
    saved.regs 22#5 (by decide),
    saved.regs 23#5 (by decide),
    saved.regs 24#5 (by decide),
    saved.regs 25#5 (by decide),
    saved.regs 26#5 (by decide),
    saved.regs 27#5 (by decide)⟩,?_⟩
  exact leafResult c.resultValid _ mem
    (FrSub.residues_reference _ _ c.leftBound c.rightBound)

end Sub

end Crypto.Kzg.Fft.ARM64
