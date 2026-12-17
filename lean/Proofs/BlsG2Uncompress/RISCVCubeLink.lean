import Proofs.BlsG2Uncompress.RISCVMulAdmission
import Proofs.BlsG2Uncompress.RISCVSquareLink

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsG2Uncompress.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants)
open Crypto.BlsFpNeg (FieldElement)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp2Add (Element)
open Crypto.BlsG2Uncompress.ARM64 (readMemoryBytes)

variable {base : Addr} {s t a b u v : CPU} {high : Bool} {events : List (List Access)}


open Crypto.BlsFp2MulStandard.RISCV64 (Resources SamePublic traceCount)

variable {x : Element}

def cubeEntry (base : Addr) (s : CPU) := entered .cube base s

theorem cube_same (base : Addr) (sp : s.reg 2#5 = t.reg 2#5) :
    SamePublic (cubeEntry base s) (cubeEntry base t) := by
  have f := entered_effect .cube base s
  have g := entered_effect .cube base t
  unfold cubeEntry
  exact ⟨f.pc.trans g.pc.symm, f.stack.trans (sp.trans g.stack.symm),
    f.third.trans ((congrArg (· + 288#64) sp).trans g.third.symm),
    f.first.trans ((congrArg (· + 192#64) sp).trans g.first.symm),
    f.second.trans (sp.trans g.second.symm), f.resume.trans g.resume.symm⟩

theorem CubeInput.resources (h : CubeInput base s a x) (room : MulPlacement (cubeEntry base s)) :
    ∃ c : Resources (base + BitVec.ofInt 64 riscvMulDelta), c.cpu = cubeEntry base a := by
  have f := entered_effect .cube base a
  apply room.resources (cube_same base h.anchors.stack)
    (h.stable.memory (entered_effect .cube base s).memory f.memory) f.pc
  · apply coeffs_valid _ (squared_valid x)
    simp only [cubeEntry, f.memory, f.first, CallSite.first, h.anchors.stack]
    exact h.square
  · apply coeffs_valid _ h.valid
    simp only [cubeEntry, f.memory, f.second, CallSite.second, h.anchors.stack]
    exact h.value

structure AddInput (base : Addr) (s t : CPU) (x : Element) : Prop where
  pc : t.pc = base + 0x164#64
  ready : WrapperReady base t
  anchors : Anchored s t
  stable : Stable s t
  fixed : Fixed s t
  value : (readFp2 t.mem (s.reg 2#5)).bytes = x
  cube : (readFp2 t.mem (s.reg 2#5 + 288#64)).bytes = cubed x
  valid : Crypto.BlsG2Neg.ValidCoordinate x

inductive CubeStep (base : Addr) (s : CPU) : List (List Access) → CPU → Prop where
  | run {head t} (prefixRun : Replay base s head (cubeEntry base s))
      (call : MulCall (cubeEntry base s) t) :
      CubeStep base s (head ++ mulEvents (cubeEntry base s)) t

theorem CubeStep.effect (step : CubeStep base a events t)
    (h : CubeInput base s a x) (room : MulPlacement (cubeEntry base s)) :
    AddInput base s t x := by
  cases step with
  | run path call =>
    have f := entered_effect .cube base a
    have stable := path.stable.trans call.stable
    have input : (cubeEntry base a).reg 11#5 = s.reg 2#5 := f.second.trans h.anchors.stack
    have mid : (cubeEntry base a).reg 10#5 = s.reg 2#5 + 192#64 :=
      f.first.trans (congrArg (· + 192#64) h.anchors.stack)
    have output : (cubeEntry base a).reg 12#5 = s.reg 2#5 + 288#64 :=
      f.third.trans (congrArg (· + 288#64) h.anchors.stack)
    have mem : (cubeEntry base a).mem = a.mem := f.memory
    refine ⟨call.pc.trans f.resume, h.ready.advance stable, (h.anchors.enter .cube base).trans call.anchors,
      h.stable.trans stable, h.fixed.trans (Fixed.trans (path.fixed h.ready.image) call.fixed), ?_, ?_, h.valid⟩
    · obtain ⟨c, eq⟩ := h.resources room
      have keep : readFp2 t.mem (c.cpu.reg 11#5) = readFp2 c.cpu.mem (c.cpu.reg 11#5) := by
        apply Crypto.BlsFp6Neg.fp2_bytes_agree _ _ c.rightValid
        intro p within
        rw [← eq] at call
        apply call.outside
        rintro (out | spill)
        · exact c.outputRight p ⟨out, within⟩
        · exact c.stackSepRight p ⟨spill, within⟩
      rw [eq, input, mem] at keep
      rw [keep]
      exact h.value
    · rw [← output, call.value, mid, input, mem, h.square, h.value]
      rfl

theorem cube_paired (ha : CubeInput base s a x) (hb : CubeInput base t b x)
    (left : MulPlacement (cubeEntry base s)) (right : MulPlacement (cubeEntry base t))
    (stack : s.reg 2#5 = t.reg 2#5) :
    ∃ ev u v, ev.length ≤ 5 + traceCount ∧ CubeStep base a ev u ∧ CubeStep base b ev v ∧
      AddInput base s u x ∧ AddInput base t v x := by
  obtain ⟨head, bound, pa, pb⟩ := invoke_paired .cube a b ha.pc hb.pc ha.ready.image hb.ready.image
    ha.ready.grants hb.ready.grants
  obtain ⟨ca, ea⟩ := ha.resources left
  obtain ⟨cb, eb⟩ := hb.resources right
  have same : SamePublic ca.cpu cb.cpu := by
    rw [ea, eb]
    exact cube_same base (ha.anchors.stack.trans (stack.trans hb.anchors.stack.symm))
  have eq := mul_public ca cb same
  obtain ⟨u, hu⟩ := run_mul ca
  obtain ⟨v, hv⟩ := run_mul cb
  rw [ea, eb] at eq
  rw [ea] at hu
  rw [eb] at hv
  have xstep := CubeStep.run pa hu
  have ystep := CubeStep.run pb hv
  rw [← eq] at ystep
  exact ⟨_, u, v, by rw [List.length_append, mul_length]; exact Nat.add_le_add_right bound _,
    xstep, ystep, xstep.effect ha left, ystep.effect hb right⟩

#print axioms cube_same
#print axioms CubeInput.resources
#print axioms CubeStep.effect
#print axioms cube_paired

end Crypto.BlsG2Uncompress.RISCV64
