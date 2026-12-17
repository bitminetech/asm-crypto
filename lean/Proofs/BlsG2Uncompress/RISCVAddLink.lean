import Proofs.BlsG2Uncompress.RISCVAddAdmission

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


open Crypto.BlsFp2AddStandard.RISCV64
open Crypto.BlsFp6Neg (fp2_bytes_agree fp2Region)
open Crypto.Baseline (Region)

variable {x : Element}

def addEntry (base : Addr) (s : CPU) := entered .add base s

def addLayout (base : Addr) (s : CPU) := addEntry base {s with pc := base + 0x164#64}

theorem add_same (base : Addr) (sp : s.reg 2#5 = t.reg 2#5) (pc : s.pc = t.pc) :
    SamePublic (addEntry base s) (addEntry base t) := by
  have f := entered_effect .add base s
  have g := entered_effect .add base t
  unfold addEntry
  exact ⟨f.pc.trans g.pc.symm, f.stack.trans (sp.trans g.stack.symm), f.resume.trans g.resume.symm,
    f.first.trans ((congrArg (· + 288#64) sp).trans g.first.symm),
    f.second.trans ((congrArg (· + BitVec.ofNat 64 (riscvTwistDelta - 0x164)) pc).trans g.second.symm),
    f.third.trans ((congrArg (· + 192#64) sp).trans g.third.symm)⟩

theorem AddInput.resources (h : AddInput base s a x) (room : AddPlacement (addLayout base s)) :
    (∃ c : Resources (base + BitVec.ofInt 64 riscvAddDelta), c.cpu = addEntry base a) ∧
    (readFp2 (addEntry base a).mem ((addEntry base a).reg 11#5)).bytes = twist := by
  have f := entered_effect .add base a
  have same : SamePublic (addEntry base a) (addLayout base s) :=
    add_same (t := {s with pc := base + 0x164#64}) base h.anchors.stack h.pc
  have stable : Stable (addLayout base s) (addEntry base a) :=
    h.stable.memory (entered_effect .add base {s with pc := base + 0x164#64}).memory f.memory
  refine ⟨room.resources same stable f.pc ?_, room.twist_bytes same stable⟩
  apply coeffs_valid _ (cubed_valid x)
  simp only [left, addEntry, f.memory, f.first, CallSite.first, h.anchors.stack]
  exact h.cube

theorem add_preserves_x (step : AddCall a t) (sp : a.reg 2#5 = s.reg 2#5)
    (output : a.reg 12#5 = s.reg 2#5 + 192#64)
    (space : FiniteParserPlacement base s) :
    readFp2 t.mem (s.reg 2#5) = readFp2 a.mem (s.reg 2#5) := by
  have room := space.room
  have upper := space.upper
  have below : (s.reg 2#5 - 32#64).toNat = (s.reg 2#5).toNat - 32 :=
    Crypto.BlsFpFromBytes.StandardRISCV64.stack_sub 32 (by omega)
  have above : (s.reg 2#5 + 192#64).toNat = (s.reg 2#5).toNat + 192 := by
    rw [BitVec.toNat_add, show (192#64).toNat = 192 from rfl, Nat.mod_eq_of_lt (by omega)]
  apply fp2_bytes_agree
  · change (s.reg 2#5).toNat + 96 ≤ 2^64
    omega
  · intro p hit
    change (s.reg 2#5).toNat ≤ p.toNat ∧ p.toNat < (s.reg 2#5).toNat + 96 at hit
    apply step.outside
    rintro (spill | out)
    · simp only [stack, frameBase, Region.Contains, sp, below] at spill
      omega
    · simp only [destination, Region.Contains, output, above] at out
      omega

structure RootInput (base : Addr) (s t : CPU) (x : Element) : Prop where
  pc : t.pc = base + 0x174#64
  ready : WrapperReady base t
  anchors : Anchored s t
  stable : Stable s t
  fixed : Fixed s t
  value : (readFp2 t.mem (s.reg 2#5)).bytes = x
  radicand : (readFp2 t.mem (s.reg 2#5 + 192#64)).bytes = rhs x
  valid : Crypto.BlsG2Neg.ValidCoordinate x

inductive AddStep (base : Addr) (s : CPU) : List (List Access) → CPU → Prop where
  | run {head t} (prefixRun : Replay base s head (addEntry base s))
      (call : AddCall (addEntry base s) t) :
      AddStep base s (head ++ trace (addEntry base s)) t

theorem AddStep.effect (step : AddStep base a events t)
    (h : AddInput base s a x) (room : AddPlacement (addLayout base s)) (space : FiniteParserPlacement base s) :
    RootInput base s t x := by
  cases step with
  | run path call =>
    have f := entered_effect .add base a
    have stable := path.stable.trans call.stable
    have mid : (addEntry base a).reg 10#5 = s.reg 2#5 + 288#64 :=
      f.first.trans (congrArg (· + 288#64) h.anchors.stack)
    have output : (addEntry base a).reg 12#5 = s.reg 2#5 + 192#64 :=
      f.third.trans (congrArg (· + 192#64) h.anchors.stack)
    have mem : (addEntry base a).mem = a.mem := f.memory
    refine ⟨call.pc.trans f.resume, h.ready.advance stable, (h.anchors.enter .add base).trans call.anchors,
      h.stable.trans stable, h.fixed.trans (Fixed.trans (path.fixed h.ready.image) call.fixed), ?_, ?_, h.valid⟩
    · rw [add_preserves_x call (f.stack.trans h.anchors.stack) output space, mem]
      exact h.value
    · rw [← output, call.value, (h.resources room).2, mid, mem, h.cube]
      rfl

theorem add_paired (ha : AddInput base s a x) (hb : AddInput base t b x)
    (roomA : AddPlacement (addLayout base s)) (roomB : AddPlacement (addLayout base t))
    (spaceA : FiniteParserPlacement base s) (spaceB : FiniteParserPlacement base t)
    (sp : s.reg 2#5 = t.reg 2#5) :
    ∃ ev u v, ev.length ≤ 5 + stepCount ∧ AddStep base a ev u ∧ AddStep base b ev v ∧
      RootInput base s u x ∧ RootInput base t v x := by
  obtain ⟨head, bound, pa, pb⟩ := invoke_paired .add a b ha.pc hb.pc ha.ready.image hb.ready.image
    ha.ready.grants hb.ready.grants
  obtain ⟨ca, ea⟩ := (ha.resources roomA).1
  obtain ⟨cb, eb⟩ := (hb.resources roomB).1
  have same : SamePublic ca.cpu cb.cpu := by
    rw [ea, eb]
    exact add_same base (ha.anchors.stack.trans (sp.trans hb.anchors.stack.symm)) (ha.pc.trans hb.pc.symm)
  have eq := public_trace ca cb same
  have hu := run_add ca
  have hv := run_add cb
  rw [ea, eb] at eq
  rw [ea] at hu
  rw [eb] at hv
  have xstep := AddStep.run pa hu
  have ystep := AddStep.run pb hv
  rw [← eq] at ystep
  exact ⟨_, _, _, by rw [List.length_append, trace_size]; exact Nat.add_le_add_right bound _,
    xstep, ystep, xstep.effect ha roomA spaceA, ystep.effect hb roomB spaceB⟩

#print axioms add_same
#print axioms AddInput.resources
#print axioms add_preserves_x
#print axioms AddStep.effect
#print axioms add_paired

end Crypto.BlsG2Uncompress.RISCV64
