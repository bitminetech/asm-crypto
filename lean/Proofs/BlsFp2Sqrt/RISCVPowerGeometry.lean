import Proofs.BlsFp2Sqrt.RISCVPowerResult
import Proofs.BlsFp2Sqrt.RISCVContext
import Proofs.BlsFp2Inverse.RISCVInverseCall

namespace Crypto.BlsFp2Sqrt.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.BlsFpPow.RISCV64.Standard (Window ReadSame)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpNeg (modulus)

structure PowerAt {base : Addr} (c : Invocation base) (s : CPU) (destination : Fin 4) : Prop where
  pc : s.pc = powerAt base
  work : s.reg 2#5 = (workArea c.cpu).base
  source : BlsFpPow.RISCV64.Standard.inputArea s = slot c.cpu 1
  result : BlsFpPow.RISCV64.Standard.outputArea s = slot c.cpu destination
  exponent : BlsFpPow.RISCV64.Standard.exponentArea s = exponentArea base
  linkAligned : (s.reg 1#5).toNat % 2 = 0
  canonical : (readLimbs s.mem (slot c.cpu 1).base).value < modulus
  distinct : destination ≠ 1

private theorem compile_pow {base : Addr} {c : Invocation base} {s t : CPU} {i : Site} {d : Fin 4}
    (here : Entered c i s t) (offset : (site i).offset % 2 = 0)
    (result : (site i).thirdArg = some (.work d)) (source : (site i).firstArg = .work 1)
    (exponent : (site i).secondArg = .sqrtExponent) (routine : (site i).routine = .power)
    (canonical : (readLimbs t.mem (slot c.cpu 1).base).value < modulus) (distinct : d ≠ 1) :
    PowerAt c t d := by
  refine ⟨?_, here.pointers.work, ?_, ?_, ?_, ?_, canonical, distinct⟩
  · rw [here.target, routine]; rfl
  · change (⟨t.reg 10#5, 48⟩ : Region) = _
    rw [here.arg0, source]; rfl
  · change (⟨t.reg 12#5, 48⟩ : Region) = _
    rw [here.arg2 _ result]; rfl
  · change (⟨t.reg 11#5, 48⟩ : Region) = _
    have normal : (site i).half = false := by
      fin_cases i <;> first | rfl | cases routine
    rw [here.arg1 normal, exponent]; rfl
  · rw [here.link]
    exact BlsFp2Inverse.RISCV64.even_offset _ _ (c.alignedCode .wrapper) (by omega)

theorem norm_power_at {base : Addr} {c : Invocation base} {s t : CPU}
    (here : Entered c 3 s t) (canonical : (readLimbs t.mem (slot c.cpu 1).base).value < modulus) :
    PowerAt c t 0 :=
  compile_pow here (by decide) rfl rfl rfl rfl canonical (by decide)

theorem delta_power_at {base : Addr} {c : Invocation base} {s t : CPU}
    (here : Entered c 7 s t) (canonical : (readLimbs t.mem (slot c.cpu 1).base).value < modulus) :
    PowerAt c t 2 :=
  compile_pow here (by decide) rfl rfl rfl rfl canonical (by decide)

def powerFrame (s : CPU) : Region := regionSlice (frame s) 112 1008

theorem power_frame {base : Addr} {c : Invocation base} {s : CPU} {d : Fin 4} (place : PowerAt c s d) :
    BlsFpPow.RISCV64.Standard.fullStack s = powerFrame c.cpu := by
  unfold BlsFpPow.RISCV64.Standard.fullStack
  change (⟨s.reg 2#5 - 1008#64, 1008⟩ : Region) = _
  rw [place.work, work_address]
  change (⟨c.cpu.reg 2 - 304#64 - 1008#64, 1008⟩ : Region) =
    ⟨c.cpu.reg 2 - 1424#64 + 112#64, 1008⟩
  congr 1
  bv_omega

theorem pow_frame_inside {base : Addr} (c : Invocation base) (p : Addr) (h : (powerFrame c.cpu).Contains p) :
    (frame c.cpu).Contains p := regionSlice_inside _ _ _ (frame_valid c)
      (by change 112 + 1008 ≤ 1424; decide) p h

theorem pow_stack_separate {base : Addr} (c : Invocation base) (i : Fin 4) :
    (powerFrame c.cpu).Disjoint (slot c.cpu i) :=
  regionSlices_disjoint _ _ _ _ _ (frame_valid c)
    (by change 112 + 1008 ≤ 1120 + 48 * Fin.val i; omega)
    (by have := i.isLt; change 1120 + 48 * Fin.val i + 48 ≤ 1424; omega)

theorem Context.sqrt_exponent {base : Addr} {c : Invocation base} {s : CPU} (ctx : Context c s) :
    (readLimbs s.mem (exponentArea base).base).value = BlsFpSqrt.exponent := by
  have same : ReadSame s.mem c.cpu.mem (exponentArea base) := fun p h => ctx.constants p (.inl h)
  rw [same.limbs c.exponent.extent (by change 48 ≤ 48; decide)]
  exact c.exponentValue

end Crypto.BlsFp2Sqrt.RISCV64
