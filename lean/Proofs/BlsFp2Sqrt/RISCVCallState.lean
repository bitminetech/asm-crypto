import Proofs.BlsFp2Sqrt.RISCVPublic
import Proofs.BlsFp2Sqrt.RISCVGeometry

namespace Crypto.BlsFp2Sqrt.RISCV64

open Crypto.RISCV64 (Addr CPU Reg reg_put reg_zero memory_put)

def routineImage : FieldRoutine → Image
  | .multiply => .multiply
  | .addition => .addition
  | .power => .power
  | .inverse => .inverse

theorem target_exact (i : Site) (base : Addr) : target i base = codeBase base (routineImage (site i).routine) := by
  fin_cases i <;> rfl

structure Pointers {base : Addr} (c : Invocation base) (s : CPU) : Prop where
  work : s.reg 2#5 = (workArea c.cpu).base
  input : s.reg 18#5 = (inputArea c.cpu).base
  output : s.reg 9#5 = (outputArea c.cpu).base
  exponent : s.reg 21#5 = (exponentArea base).base

theorem captured_pointers {base : Addr} (c : Invocation base) :
    Pointers c (Crypto.AES128CTR.RISCV64.runDecoded capture c.cpu) := by
  have effect := capture_effect c.cpu
  exact ⟨effect.stack, effect.input, effect.output,
    effect.exponent.trans (congrArg (fun a => (exponentArea a).base) c.pc)⟩

theorem pointer_address {base : Addr} {c : Invocation base} {s : CPU}
    (layout : Pointers c s) (ptr : Pointer) :
    ptr.address s = (operandArea base c.cpu ptr).base := by
  cases ptr with
  | input lane =>
    change s.reg 18 + BitVec.ofNat 64 (48 * lane.val) = ((inputArea c.cpu).base + BitVec.ofNat 64 (48 * lane.val))
    exact congrArg (fun a => a + BitVec.ofNat 64 (48 * lane.val)) layout.input
  | work lane =>
    change s.reg 2#5 + BitVec.ofNat 64 (48 * lane.val) =
      (frame c.cpu).base + BitVec.ofNat 64 (1120 + 48 * lane.val)
    rw [layout.work]
    change (frame c.cpu).base + 1120#64 + BitVec.ofNat 64 (48 * lane.val) = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  | sqrtExponent => exact layout.exponent

def entered (i : Site) (s : CPU) := (site i).call.step (arguments i s)

structure Entered {base : Addr} (c : Invocation base) (i : Site) (s out : CPU) : Prop where
  target : out.pc = codeBase base (routineImage (site i).routine)
  link : out.reg 1#5 = resume i base
  arg0 : out.reg 10#5 = (operandArea base c.cpu (site i).firstArg).base
  arg1 : out.reg 11#5 = (operandArea base c.cpu (site i).secondArg).base
  arg2 : ∀ ptr, (site i).thirdArg = some ptr → out.reg 12#5 = (operandArea base c.cpu ptr).base
  half : (site i).half = true → out.reg 12#5 = (halfArea base).base
  pointers : Pointers c out
  memory : out.mem = s.mem

theorem enter_effect {base : Addr} (c : Invocation base) (i : Site) (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 (site i).start) (layout : Pointers c s) :
    Entered c i s (entered i s) := by
  have prep := prepare_effect i s base pc
  have prepareAddr (p : Pointer) := pointer_address layout p
  have final := call_effect i _ base prep.pc
  unfold entered
  rw [final]
  have different (r : Reg) (hr : r ≠ (1 : Reg)) :
      ({ (arguments i s).put 1 (resume i base) with pc := target i base }).reg r = (arguments i s).reg r := by
    change ((arguments i s).put 1 (resume i base)).reg r = _
    by_cases zero : r = (0 : Reg)
    · subst r
      exact (reg_zero _).trans (reg_zero _).symm
    · rw [reg_put, if_neg zero, if_neg hr]
  refine ⟨target_exact i base, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change ((arguments i s).put 1 (resume i base)).reg 1 = _
    simp [reg_put]
  · exact (different _ (by decide)).trans (prep.arg0.trans (prepareAddr _))
  · exact (different _ (by decide)).trans (prep.arg1.trans (prepareAddr _))
  · intro ptr found
    have ordinary : (site i).half = false := by
      fin_cases i <;> (first | rfl | cases found)
    exact (different _ (by decide)).trans (prep.arg2.trans (by
      simpa only [third, ordinary, Bool.false_eq_true, if_false, found, Option.map_some, Option.getD_some] using prepareAddr ptr))
  · intro h
    exact (different _ (by decide)).trans (prep.arg2.trans (if_pos h))
  · refine ⟨?_, ?_, ?_, ?_⟩
    · exact (different _ (by decide)).trans ((prep.remains _ (by decide) (by decide) (by decide)).trans layout.work)
    · exact (different _ (by decide)).trans ((prep.remains _ (by decide) (by decide) (by decide)).trans layout.input)
    · exact (different _ (by decide)).trans ((prep.remains _ (by decide) (by decide) (by decide)).trans layout.output)
    · exact (different _ (by decide)).trans ((prep.remains _ (by decide) (by decide) (by decide)).trans layout.exponent)
  · exact (memory_put (arguments i s) 1 (resume i base)).trans prep.memory

end Crypto.BlsFp2Sqrt.RISCV64
