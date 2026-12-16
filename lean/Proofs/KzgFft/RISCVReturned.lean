import Proofs.KzgFft.RISCVMulCall
import Proofs.KzgFft.RISCVComposite
import Proofs.KzgFrAdd.RISCVEqual
import Proofs.KzgFrSub.RISCVEqual
import Proofs.KzgQuotientInDomain.RISCVLeaf
import Proofs.KzgFft.LeafResult
import Proofs.KzgBatchInverse.RISCVMulPair

namespace Crypto.Kzg.Fft.RISCV64
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU BorrowAgreement)
open Crypto.Poly1305.RISCV64 (execute)

set_option maxHeartbeats 2000000
set_option maxRecDepth 22000

abbrev view (s : CPU) := s.mem

structure ChildReturn (s t : CPU) : Prop where
  pc : t.pc = s.reg 1#5
  stack : t.reg 2#5 = s.reg 2#5
  dest : t.reg 9#5 = s.reg 9#5
  source : t.reg 18#5 = s.reg 18#5
  count : t.reg 19#5 = s.reg 19#5
  index : t.reg 20#5 = s.reg 20#5
  input : t.reg 21#5 = s.reg 21#5
  output : t.reg 22#5 = s.reg 22#5
  inverse : t.reg 23#5 = s.reg 23#5
  cursor : t.reg 24#5 = s.reg 24#5
  root : t.reg 25#5 = s.reg 25#5

namespace Multiply
open Crypto.Kzg.BatchInverse.RISCV64.Multiply (native)
open Crypto.Kzg.FrMul.RISCV64

theorem returned {base : Address} (c : Invocation base) :
    ChildReturn c.cpu (execute program c.cpu) := by
  obtain ⟨_,path⟩ := native c
  have h := result_from_agreement c path (BorrowAgreement.refl _ _)
  exact ⟨h.pc,h.stack,h.saved 9#5 (by decide),h.saved 18#5 (by decide),h.saved 19#5 (by decide),
    h.saved 20#5 (by decide),h.saved 21#5 (by decide),h.saved 22#5 (by decide),
    h.saved 23#5 (by decide),h.saved 24#5 (by decide),h.saved 25#5 (by decide)⟩

end Multiply

namespace Add
open Crypto.Kzg.FrAdd.RISCV64
open Crypto.Kzg.FrAdd.RISCV64.Quotient

theorem answer_correct {base : Address} (c : Invocation base) :
    ChildReturn c.cpu (Crypto.P256.ModAdd.RISCV64.execute code c.cpu) ∧
    LeafResult FrAdd.referenceBytes (view c.cpu) (view (Crypto.P256.ModAdd.RISCV64.execute code c.cpu))
      (c.cpu.reg 10#5) (c.cpu.reg 11#5) (c.cpu.reg 12#5) := by
  have eq := serial_effect c.cpu (by rw [c.pc];exact c.constantsMatch)
  obtain ⟨mem,pc,sp,_⟩ := eq
  have saved := preserves_registers c.cpu
  refine ⟨⟨pc.trans (Crypto.HMACSHA256.RISCV64.aligned_link _ c.returnAligned),sp,
    saved 9#5 (by decide),
    saved 18#5 (by decide),
    saved 19#5 (by decide),
    saved 20#5 (by decide),
    saved 21#5 (by decide),
    saved 22#5 (by decide),
    saved 23#5 (by decide),
    saved 24#5 (by decide),
    saved 25#5 (by decide)⟩,?_⟩
  exact leafResult c.resultValid _ mem
    (FrAdd.residues_reference _ _ c.leftBound c.rightBound)

end Add

namespace Sub
open Crypto.Kzg.FrSub.RISCV64
open Crypto.Kzg.FrSub.RISCV64.Quotient

theorem answer_correct {base : Address} (c : Invocation base) :
    ChildReturn c.cpu (Crypto.P256.ModAdd.RISCV64.execute code c.cpu) ∧
    LeafResult FrSub.referenceBytes (view c.cpu) (view (Crypto.P256.ModAdd.RISCV64.execute code c.cpu))
      (c.cpu.reg 10#5) (c.cpu.reg 11#5) (c.cpu.reg 12#5) := by
  have eq := serial_effect c.cpu (by rw [c.pc];exact c.constantsMatch)
  rw [← execute_lift] at eq
  obtain ⟨mem,pc,sp,_⟩ := eq
  have saved := preserves_registers c.cpu
  refine ⟨⟨pc.trans (Crypto.HMACSHA256.RISCV64.aligned_link _ c.returnAligned),sp,
    saved 9#5 (by decide),
    saved 18#5 (by decide),
    saved 19#5 (by decide),
    saved 20#5 (by decide),
    saved 21#5 (by decide),
    saved 22#5 (by decide),
    saved 23#5 (by decide),
    saved 24#5 (by decide),
    saved 25#5 (by decide)⟩,?_⟩
  exact leafResult c.resultValid _ mem
    (FrSub.residues_reference _ _ c.leftBound c.rightBound)

end Sub

end Crypto.Kzg.Fft.RISCV64
