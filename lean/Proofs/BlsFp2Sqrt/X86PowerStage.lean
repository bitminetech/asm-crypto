import Proofs.BlsFp2Sqrt.X86CapturePair
import Proofs.BlsFp2Sqrt.X86PowerCall

namespace Crypto.BlsFp2Sqrt.X86_64

variable [build : SqrtBuild]

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView byteView_read)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ARM64.Imported (read8_of_cell)
open Crypto.BlsFp6Mul (fromFp toFp)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpInverse.X86_64.Standard (limbs_kept)
open Crypto.BlsFp2Inverse.X86_64 (childAuthority)

set_option maxRecDepth 18000

theorem return_apart {base : Val} (c : Invocation base) (j : Fin 4) :
    (nestedReturn c.cpu).Disjoint (slot c.cpu j) :=
  Crypto.HMACSHA256.regionSlices_disjoint _ _ _ _ _ (frame_valid c)
    (by change 1008+8 ≤ 1016+48*Fin.val j; omega)
    (by have := j.isLt; change 1016+48*Fin.val j+48 ≤ 1264; omega)

theorem power_input_same {base : Val} {c : Invocation base} {i : Site} {s t : Cpu}
    (r : Entered c i s t) :
    workspace c.cpu t 1 = workspace c.cpu s 1 := by
  apply congrArg Crypto.BlsFpNeg.Words.value
  apply limbs_kept s.mem t.mem _ (slot_valid c 1) (by change 48 ≤ 48; decide)
  intro p inside
  have same := entry_cells r p (fun h => return_apart c 1 p ⟨h, inside⟩)
  rw [← byteView_read t.mem p, ← byteView_read s.mem p]
  exact read8_of_cell p same

private theorem pow_exponent {base : Val} {c : Invocation base} {s : Cpu} {j : Fin 4}
    (point : PowerAt c s j) (ctx : Context c s) :
    (powerInvocation point ctx).exponentWords.value = BlsFpSqrt.exponent := by
  change (readLimbs s.mem (BlsFpPow.X86_64.Standard.exponentArea s).base).value = _
  rw [point.exponent]
  have same := limbs_kept c.cpu.mem s.mem (exponentArea base) c.exponent.extent (by change 48 ≤ 48; decide)
    (fun p h => ctx.constants p (.inl h))
  rw [same]
  exact c.exponentValue

private theorem child_public {base : Val} {c d : Invocation base} {s t : Cpu} {j : Fin 4}
    (pub : SamePublic c d) (one : PowerAt c s j) (two : PowerAt d t j) (cs : Context c s) (ct : Context d t)
    (link : s.mem.readSize .q (s.regs.get .rsp) = t.mem.readSize .q (t.regs.get .rsp)) :
    BlsFpPow.X86_64.Standard.SamePublic (powerInvocation one cs) (powerInvocation two ct) := by
  refine ⟨?_, ?_, ?_, ?_, (pow_exponent one cs).trans (pow_exponent two ct).symm, link⟩
  · change s.regs.get .rsp = t.regs.get .rsp
    rw [one.stack, two.stack, work_address, work_address, pub.stack]
  · exact congrArg Region.base (one.source.trans ((operand_public pub (.work 1)).trans two.source.symm))
  · exact congrArg Region.base (one.destination.trans ((operand_public pub (.work j)).trans two.destination.symm))
  · exact congrArg Region.base (one.exponent.trans two.exponent.symm)

structure PowerUpdated {base : Val} (c : Invocation base) (i : Site) (j : Fin 4) (before out : Cpu) : Prop where
  pc : out.rip = resume i base
  pointers : Pointers c out
  live : out.ms = none
  context : Context c out
  firstFlag : out.regs.get .r12 = before.regs.get .r12
  secondFlag : out.regs.get .r13 = before.regs.get .r13
  value : workspace c.cpu out j = fromFp (BlsFp2Sqrt.power (toFp (workspace c.cpu before 1)))
  frame : ∀ p, ¬(powerFrame c.cpu).Contains p → ¬(nestedReturn c.cpu).Contains p → ¬(slot c.cpu j).Contains p →
    out.mem.read p = before.mem.read p

private theorem finish_pow {base : Val} {c : Invocation base} {i : Site} {j : Fin 4} {s mid out : Cpu}
    (r : Entered c i s mid) (atPower : PowerAt c mid j) (ctx : Context c out)
    (result : PowerResult mid out BlsFpSqrt.exponent) : PowerUpdated c i j s out := by
  have value := result.value
  rw [atPower.source, atPower.destination] at value
  have numerical : workspace c.cpu out j = fromFp (BlsFp2Sqrt.power (toFp (workspace c.cpu mid 1))) := value
  rw [power_input_same r] at numerical
  have stack : out.regs.get .rsp = (workArea c.cpu).base := by
    rw [result.stack, r.stack, BitVec.sub_add_cancel]
  exact ⟨result.returns.trans (scalar_return r), ⟨stack, (result.saved 1).trans r.input,
      (result.saved 0).trans r.output, (result.saved 4).trans r.exponent⟩, result.live, ctx,
   (result.saved 2).trans r.firstFlag, (result.saved 3).trans r.secondFlag, numerical,
    fun p stk link outp =>
      (result.frame p (fun h => stk (power_frame atPower ▸ h)) (fun h => outp (atPower.destination ▸ h))).trans
      (by rw [← byteView_read mid.mem p, ← byteView_read s.mem p]; exact read8_of_cell p (entry_cells r p link))⟩

theorem power_stage {base : Val} {c d : Invocation base} (pub : SamePublic c d)
    {i : Site} {j : Fin 4} (place : (i = 3 ∧ j = 0) ∨ (i = 7 ∧ j = 2)) {s t : Cpu}
    (a : AtCall c i s) (b : AtCall d i t)
    (canonS : workspace c.cpu s 1 < modulus) (canonT : workspace d.cpu t 1 < modulus) :
    ∃ x y events, events.length ≤ 501000 ∧ LinkedReplay (family base) c.authority s events x ∧ LinkedReplay (family base) d.authority t events y ∧
      PowerUpdated c i j s x ∧ PowerUpdated d i j t y := by
  obtain ⟨first, ctxS, rS⟩ := invoke_run a
  obtain ⟨second, ctxT, rT⟩ := invoke_run b
  have location {k : Invocation base} {before entry : Cpu}
      (r : Entered k i before entry) (canon : workspace k.cpu before 1 < modulus) : PowerAt k entry j := by
    have input : workspace k.cpu entry 1 < modulus := (power_input_same r).symm ▸ canon
    rcases place with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact power_entered r rfl rfl rfl rfl input (scalar_resume k _) (by decide)
    · exact power_entered r rfl rfl rfl rfl input (scalar_resume k _) (by decide)
  have atS := location rS canonS
  have atT := location rT canonT
  have callS : (powerInvocation atS ctxS).authority = childAuthority c.authority (PowerScope base (entered i s)) := rfl
  have callT : (powerInvocation atT ctxT).authority = childAuthority d.authority (PowerScope base (entered i t)) := rfl
  have common := child_public pub atS atT ctxS ctxT ((scalar_return rS).trans (scalar_return rT).symm)
  obtain ⟨x, y, trace, child, nextS, nextT, vx, vy⟩ := powers_pair (powerInvocation atS ctxS) (powerInvocation atT ctxT) callS callT common
  rw [pow_exponent atS ctxS] at vx
  rw [pow_exponent atT ctxT] at vy
  have setup := call_trace_public pub i a.live b.live a.pc b.pc a.pointers b.pointers
  rw [← setup] at second
  have small : (callTrace i s ++ trace).length ≤ 501000 := by
    rw [List.length_append]
    have lead := call_trace_bound i s
    change trace.length ≤ 500000 at child
    omega
  exact ⟨x, y, _, small, first.append nextS, second.append nextT, finish_pow rS atS (ctxS.advance nextS) vx,
    finish_pow rT atT (ctxT.advance nextT) vy⟩

end Crypto.BlsFp2Sqrt.X86_64
