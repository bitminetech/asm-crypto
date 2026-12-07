import Proofs.BlsPsi2.RISCVReturn

namespace Crypto.BlsPsi2.RISCV64

open Crypto.RISCV64 (Addr CPU Reg)
open Crypto.AES128CTR.RISCV64 (Op observations observations_append linear_run_pc)
open Crypto.P256.ModAdd.RISCV64 (sized_phase_public sizedPhaseChecked)

private theorem plain_public {s t : CPU} {ops : List Op} (pc : s.pc = t.pc)
    (code : sizedPhaseChecked 304 [] [] ops = true)
    (linear : Crypto.P256.ModAdd.RISCV64.publicPath ops = true) :
    observations ops s = observations ops t :=
  sized_phase_public code linear pc (by intro r h; change r ∈ ([] : List Reg) at h; simp at h)

theorem scale_trace_public {s t : CPU} (pc : s.pc = t.pc) : scaleTrace s = scaleTrace t :=
  plain_public pc (by decide +kernel) (by decide +kernel)

theorem negate_trace_public {s t : CPU} (pc : s.pc = t.pc) : negateTrace s = negateTrace t :=
  plain_public pc (by decide +kernel) (by decide +kernel)

theorem selected_trace_public {s t : CPU} (y : Bool) (pc : s.pc = t.pc) (point : s.reg 9 = t.reg 9) :
    selectedTrace y s = selectedTrace y t := by
  have initial : observations (selectArgs y) s = observations (selectArgs y) t :=
    plain_public pc (by cases y <;> decide +kernel) (by cases y <;> decide +kernel)
  rw [selectedTrace,selectedTrace,initial,pc,point]

theorem normalization_trace_public {base : Addr} {c d : Invocation base} {s t : CPU}
    (left : BeforeNormal c s) (right : BeforeNormal d t) (same : SamePublic c.cpu d.cpu) :
    normalizationTrace s = normalizationTrace t := by
  have pc : s.pc = t.pc := left.pc.trans right.pc.symm
  have point : s.reg 9 = t.reg 9 := left.point.trans (same.2.2.1.trans right.point.symm)
  have normal : observations normalizeArgs s = observations normalizeArgs t :=
    plain_public pc (by decide +kernel) (by decide +kernel)
  have atZero : (maskedOneCPU s).pc = (maskedOneCPU t).pc :=
    (normalization left).2.maskPC.trans (normalization right).2.maskPC.symm
  have zeroes : observations zeroArgs (maskedOneCPU s) = observations zeroArgs (maskedOneCPU t) :=
    plain_public atZero (by decide +kernel) (by decide +kernel)
  rw [normalizationTrace,normalizationTrace,normal,zeroes,pc,point]

theorem leave_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2) :
    observations leave s = observations leave t := by
  have saves := sized_phase_public leave_windows.1 (by decide +kernel) pc (by
    intro r h
    change r ∈ ([2] : List Reg) at h
    obtain rfl := List.mem_singleton.mp h
    exact sp)
  have tail : (Crypto.AES128CTR.RISCV64.runDecoded restoreOps s).pc =
      (Crypto.AES128CTR.RISCV64.runDecoded restoreOps t).pc := by
    rw [linear_run_pc _ _ (by decide +kernel),linear_run_pc _ _ (by decide +kernel),pc]
  have exit := plain_public tail leave_windows.2 (by decide +kernel)
  rw [leave_parts,observations_append,observations_append,saves,exit]

end Crypto.BlsPsi2.RISCV64
