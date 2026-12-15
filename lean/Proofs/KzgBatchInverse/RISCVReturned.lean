import Proofs.KzgBatchInverse.RISCVMulPair
import Proofs.KzgBatchInverse.RISCVInverseCall
import Proofs.KzgBatchInverse.RISCVMulCall

namespace Crypto.Kzg.BatchInverse.RISCV64
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU BorrowAgreement)
open Crypto.Poly1305.RISCV64 (execute)

set_option maxHeartbeats 2000000
set_option maxRecDepth 22000

structure ChildReturn (s t : CPU) : Prop where
  pc : t.pc = s.reg 1#5
  stack : t.reg 2#5 = s.reg 2#5
  dest : t.reg 9#5 = s.reg 9#5
  source : t.reg 18#5 = s.reg 18#5
  count : t.reg 19#5 = s.reg 19#5
  index : t.reg 20#5 = s.reg 20#5
  input : t.reg 21#5 = s.reg 21#5
  output : t.reg 22#5 = s.reg 22#5

namespace Multiply
open Crypto.Kzg.FrMul.RISCV64

theorem returned {base : Address} (c : Invocation base) :
    ChildReturn c.cpu (execute program c.cpu) := by
  obtain ⟨_,path⟩ := native c
  have h := result_from_agreement c path (BorrowAgreement.refl _ _)
  exact ⟨h.pc,h.stack,h.saved 9#5 (by decide),h.saved 18#5 (by decide),h.saved 19#5 (by decide),
    h.saved 20#5 (by decide),h.saved 21#5 (by decide),h.saved 22#5 (by decide)⟩

end Multiply

namespace Inversion
open Crypto.Kzg.FrPow.RISCV64

theorem returned {base : Address} (c : Call base) :
    ChildReturn c.cpu (result c) := by
  have h := c.child.serial_result.2
  refine ⟨h.pc.trans ?_,h.stack.trans ?_,(h.saved 2).trans ?_,(h.saved 3).trans ?_,(h.saved 4).trans ?_,(h.saved 5).trans ?_,(h.saved 6).trans ?_,(h.saved 7).trans ?_⟩
  all_goals rw [c.childCPU]
  · exact Crypto.Kzg.FrInverse.Qualified.RISCV64.entered_saved c.cpu 1#5 (by decide) (by decide)
  · exact Crypto.Kzg.FrInverse.Qualified.RISCV64.entered_saved c.cpu 2#5 (by decide) (by decide)
  · exact Crypto.Kzg.FrInverse.Qualified.RISCV64.entered_saved c.cpu 9#5 (by decide) (by decide)
  · exact Crypto.Kzg.FrInverse.Qualified.RISCV64.entered_saved c.cpu 18#5 (by decide) (by decide)
  · exact Crypto.Kzg.FrInverse.Qualified.RISCV64.entered_saved c.cpu 19#5 (by decide) (by decide)
  · exact Crypto.Kzg.FrInverse.Qualified.RISCV64.entered_saved c.cpu 20#5 (by decide) (by decide)
  · exact Crypto.Kzg.FrInverse.Qualified.RISCV64.entered_saved c.cpu 21#5 (by decide) (by decide)
  · exact Crypto.Kzg.FrInverse.Qualified.RISCV64.entered_saved c.cpu 22#5 (by decide) (by decide)

end Inversion
end Crypto.Kzg.BatchInverse.RISCV64
