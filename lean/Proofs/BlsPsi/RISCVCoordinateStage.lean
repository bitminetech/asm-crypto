import Proofs.BlsPsi.RISCVConjugationResult

namespace Crypto.BlsPsi.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Reg Access)
open Crypto.AES128CTR.RISCV64 (runDecoded observations run_keeps_register)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay fragment_replay)
open Crypto.BlsPsi2 (readCoordinate)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsPsi.ARM64 (constantValue constant_reduced conjugate_reduced)
open Crypto.HMACSHA256.RISCV64 (frameSlot)

private theorem multiply_packet_keeps (s : CPU) (y : Bool) : CoordinateKept s (runDecoded (mulPacket y) s) := by
  intro r member
  apply run_keeps_register
  simp only [coordinateRegs,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases y <;> decide +kernel

private theorem saved_coordinate {s t : CPU} (series : ∀ i : Fin 13,
    t.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register) (sp : t.reg 2 = s.reg 2)
    (platform : t.reg 3 = s.reg 3 ∧ t.reg 4 = s.reg 4) : CoordinateKept s t := by
  intro r member
  simp only [coordinateRegs,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact sp
  · exact platform.1
  · exact platform.2
  · exact series 2
  · exact series 3
  · exact series 4
  · exact series 5

theorem constant_value {base : Addr} {c : Invocation base} {s : CPU} (ctx : Context c s) (y : Bool) :
    readCoordinate s.mem (multiplierSlice base y).base = constantValue y := by
  let w := mul_windows c y
  have same := BlsFp6Neg.fp2_bytes_agree s.mem c.cpu.mem w.left
    (fun p h => ctx.constant p (.inl (w.leftIn p h)))
  have q := congrArg BlsFp2Add.Coefficients.values same
  have initial : readCoordinate c.cpu.mem (multiplierSlice base y).base = constantValue y := by
    cases y
    · change readCoordinate c.cpu.mem ((multipliersArea base).base+0#64) = xMultiplier
      rw [BitVec.add_zero]; exact c.xMultiplierValue
    · exact c.yMultiplierValue
  exact q.trans initial

private theorem canonical_coordinate (m : Arm64.Memory) (p : Addr)
    (r : BlsFp6Mul.reduced (readCoordinate m p)) : (Mul.inputCoefficients m p).canonical := r

structure CoordinateResult {base : Addr} (c : Invocation base) (y : Bool) (s t : CPU) : Prop where
  pc : t.pc = base+BitVec.ofNat 64 (if y then 172 else 124)
  sp : t.reg 2 = c.cpu.reg 2-400#64
  context : Context c t
  registers : CoordinateKept s t
  value : readCoordinate t.mem (workCoordinate c.cpu y).base =
    BlsFp6Mul.product (constantValue y) (conjugate (readCoordinate s.mem (workCoordinate c.cpu y).base))
  outside : ∀ p, ¬(workCoordinate c.cpu y).Contains p → ¬(temporary c.cpu).Contains p →
    ¬(multiplyStack c.cpu).Contains p → t.mem.cells p = s.mem.cells p

structure CoordinateExecution {base : Addr} (c : Invocation base) (y : Bool) (s t : CPU)
    (negEvents mulEvents : List (List Access)) : Prop where
  letEntry : ConjugateEntry c y s
  negateTrace : negEvents = observations Neg.code (negChild y s)
  negate : Replay BlsFpNeg.StandardImage.riscvInstructions (Child.negX.base base) (negChild y s) negEvents (negated (negChild y s))
  multiplyPrelude : Replay riscvInstructions base (negated (negChild y s))
    (observations (mulPacket y) (negated (negChild y s))) (runDecoded (mulPacket y) (negated (negChild y s)))
  multiplyGeometry : MulCoordinates c y (runDecoded (mulPacket y) (negated (negChild y s)))
  multiplyCall : ∃ actual : Mul.Invocation (Child.mulX.base base),
    actual.cpu = Crypto.BlsFp6Mul.RISCV64.view
      (Mul.parameters (runDecoded (mulPacket y) (negated (negChild y s))))
      (runDecoded (mulPacket y) (negated (negChild y s))) ∧ mulEvents = Mul.trace actual.cpu
  multiplier : MultiplyPath c (runDecoded (mulPacket y) (negated (negChild y s))) mulEvents t
  result : CoordinateResult c y s t

set_option maxRecDepth 18000 in
set_option maxHeartbeats 14000000 in
theorem coordinate_serial {base : Addr} {c : Invocation base} {s : CPU} {y : Bool}
    (ready : ConjugateReady c y s) (pool : s.reg 19 = (multipliersArea base).base) :
    ∃ out negEvents mulEvents, CoordinateExecution c y s out negEvents mulEvents := by
  let e : ConjugateEntry c y s := conjugate_entry ready
  let n := negChild y s
  let mid := negated n
  let child := runDecoded (mulPacket y) mid
  have a : NegEntry (Child.negX.base base) n := e.admitted
  have negPath : Replay BlsFpNeg.StandardImage.riscvInstructions (Child.negX.base base) n (observations Neg.code n) mid :=
    fragment_replay Neg.checked_image (by simpa using a.pc) a.mapping a.text (Neg.call_grants a.grants)
  have conj : Conjugated c y s mid := conjugation_result ready e negPath
  have multiplier : mid.reg 19 = (multipliersArea base).base := (conj.registers 19 (by decide)).trans pool
  have pre := multiply_dispatch y conj.ctx conj.pc
  have g : MulCoordinates c y child := mul_coordinates y conj.pc conj.sp multiplier
  have enter := multiply_at_child y conj.pc
  have before := multiply_arguments mid y
  have same : child.mem = mid.mem := enter.mem.trans before.2.2.2.2.1
  have current := conj.ctx.advance pre
  have coeff : readCoordinate child.mem (Mul.rightInput child).base =
      conjugate (readCoordinate s.mem (workCoordinate c.cpu y).base) := by
    rw [g.right,same]; exact conj.value
  have factor : readCoordinate child.mem (Mul.leftInput child).base = constantValue y := by
    rw [g.left]; exact constant_value current y
  have values : MultiplyValues c child := ⟨canonical_coordinate _ _ (factor.symm ▸ constant_reduced y),
    canonical_coordinate _ _ (coeff.symm ▸ conjugate_reduced _ ready.reduced)⟩
  obtain ⟨out,path,m⟩ := multiply_result g current values
  have result := m.value
  have right : readCoordinate child.mem (temporary c.cpu).base =
      conjugate (readCoordinate s.mem (workCoordinate c.cpu y).base) := by rw [same]; exact conj.value
  rw [constant_value current y,right] at result
  have kept : CoordinateKept s out :=
    fun r h => (saved_coordinate m.saved (m.sp.trans g.sp.symm) m.platform r h).trans
      ((multiply_packet_keeps mid y r h).trans (conj.registers r h))
  refine ⟨out,observations Neg.code n,Mul.trace (multiply_inputs c g current values).cpu,
    ⟨e,rfl,negPath,pre,g,?_,path,⟨m.pc.trans (by cases y <;> rfl),m.sp,m.context,kept,result,?_⟩⟩⟩
  · exact ⟨multiply_inputs c g current values,rfl,rfl⟩
  · intro p target tmp stack
    exact (m.frame p target stack).trans ((congrArg (fun mem : Arm64.Memory => mem.cells p) same).trans (conj.outside p tmp))

end Crypto.BlsPsi.RISCV64
