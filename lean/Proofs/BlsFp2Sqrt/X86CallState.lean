import Proofs.BlsFp2Sqrt.X86Children

namespace Crypto.BlsFp2Sqrt.X86_64

variable [build : SqrtBuild]

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice)

def routineImage : FieldRoutine → Image
  | .multiply => .multiply
  | .addition => .addition
  | .power => .power
  | .inverse => .inverse

theorem target_exact (i : Site) (base : Val) : target i base = codeBase base (routineImage (site i).routine) := by
  fin_cases i <;> rfl

def coefficient (s : Cpu) (i : Fin 2) : Region := regionSlice (inputArea s) (48 * Fin.val i) 48

def operandArea (base : Val) (s : Cpu) : Pointer → Region
  | .input i => coefficient s i
  | .work i => slot s i
  | .sqrtExponent => exponentArea base

structure Pointers {base : Val} (c : Invocation base) (s : Cpu) : Prop where
  work : s.regs.get .rsp = (workArea c.cpu).base
  input : s.regs.get .rbp = (inputArea c.cpu).base
  output : s.regs.get .rbx = (outputArea c.cpu).base
  exponent : s.regs.get .r14 = (exponentArea base).base

theorem captured_pointers {base : Val} (c : Invocation base) :
    Pointers c (Crypto.ChaCha20.X86_64.execute capture c.cpu) := by
  have effect := capture_effect c.cpu c.active
  exact ⟨effect.stack, effect.input, effect.output,
    effect.exponent.trans (congrArg (fun a => (exponentArea a).base) c.pc)⟩

theorem pointer_address {base : Val} {c : Invocation base} {s : Cpu}
    (layout : Pointers c s) (ptr : Pointer) : ptr.address s = (operandArea base c.cpu ptr).base := by
  cases ptr with
  | input lane =>
    exact congrArg (fun a => a + BitVec.ofNat 64 (48 * Fin.val lane)) layout.input
  | work lane =>
    change s.regs.get .rsp + BitVec.ofNat 64 (48 * Fin.val lane) =
      (frame c.cpu).base + BitVec.ofNat 64 (1016 + 48 * Fin.val lane)
    rw [layout.work]
    change (frame c.cpu).base + 1016#64 + BitVec.ofNat 64 (48 * Fin.val lane) = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  | sqrtExponent => exact layout.exponent

def entered (i : Site) (s : Cpu) := step (site i).call (arguments i s)

structure Entered {base : Val} (c : Invocation base) (i : Site) (s out : Cpu) : Prop where
  target : out.rip = codeBase base (routineImage (site i).routine)
  stack : out.regs.get .rsp = (workArea c.cpu).base - 8#64
  input : out.regs.get .rbp = (inputArea c.cpu).base
  output : out.regs.get .rbx = (outputArea c.cpu).base
  exponent : out.regs.get .r14 = (exponentArea base).base
  arg0 : out.regs.get .rdi = (operandArea base c.cpu (site i).firstArg).base
  arg1 : (site i).half = false → out.regs.get .rsi = (operandArea base c.cpu (site i).secondArg).base
  arg2 : ∀ ptr, (site i).thirdArg = some ptr → out.regs.get .rdx = (operandArea base c.cpu ptr).base
  half : (site i).half = true → out.regs.get .rsi = (halfArea base).base
  memory : out.mem = s.mem.writeSize .q ((workArea c.cpu).base - 8#64) (resume i base)
  live : out.ms = none
  firstFlag : out.regs.get .r12 = s.regs.get .r12
  secondFlag : out.regs.get .r13 = s.regs.get .r13

theorem enter_effect {base : Val} (c : Invocation base) (i : Site) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 (site i).start) (layout : Pointers c s) :
    Entered c i s (entered i s) := by
  have prep := prepare_effect i s base live pc
  have enteredPC := target_exact i base
  have targetValid := (congrArg canonical enteredPC).trans (c.childPC (routineImage (site i).routine))
  have called := call_effect i (arguments i s) base prep.live prep.pc targetValid
  unfold entered
  rw [called]
  have other (r : GPR) (d0 : r ≠ .rdi) (d1 : r ≠ .rsi) (d2 : r ≠ .rdx) :
      (arguments i s).regs.get r = s.regs.get r := by
    rw [prep.registers]
    simp only [Regs.get_set_ne _ _ _ _ (Ne.symm d0), Regs.get_set_ne _ _ _ _ (Ne.symm d1),
      Regs.get_set_ne _ _ _ _ (Ne.symm d2)]
  have priorStack : (arguments i s).regs.get .rsp = (workArea c.cpu).base :=
    (other _ (by decide) (by decide) (by decide)).trans layout.work
  constructor
  · exact enteredPC
  · simp only [Regs.get_set_same, priorStack]
  · simpa only [Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rbp)] using
      (other _ (by decide) (by decide) (by decide)).trans layout.input
  · simpa only [Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rbx)] using
      (other _ (by decide) (by decide) (by decide)).trans layout.output
  · simpa only [Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .r14)] using
      (other _ (by decide) (by decide) (by decide)).trans layout.exponent
  · simp (config := {decide := true}) only [prep.registers, Regs.get_set_same, Regs.get_set_ne]
    exact pointer_address layout _
  · simp (config := {decide := true}) only [prep.registers, Regs.get_set_same, Regs.get_set_ne]
    intro ordinary
    simpa only [second, ordinary, Bool.false_eq_true, if_false] using pointer_address layout (site i).secondArg
  · intro ptr found
    simp (config := {decide := true}) only [prep.registers, Regs.get_set_same, Regs.get_set_ne]
    simpa only [third, found, Option.map_some, Option.getD_some] using
      pointer_address layout ptr
  · intro h
    simp (config := {decide := true}) only [prep.registers, Regs.get_set_same, Regs.get_set_ne]
    exact if_pos h
  · change (arguments i s).mem.writeSize .q ((arguments i s).regs.get .rsp - 8#64) (resume i base) = _
    rw [priorStack, prep.memory]
  · exact prep.live

  · simpa only [Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .r12)] using
      other .r12 (by decide) (by decide) (by decide)
  · simpa only [Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .r13)] using
      other .r13 (by decide) (by decide) (by decide)

end Crypto.BlsFp2Sqrt.X86_64
