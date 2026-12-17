import Proofs.BlsG2Uncompress.RISCVSerialPair

set_option maxRecDepth 24000
set_option maxHeartbeats 920000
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


def workLayout (s : CPU) : CPU := (s.put 2#5 (s.reg 2#5 - 512#64)).put 18#5 (s.reg 11#5)

-- Every child address and constant here is evaluated in the caller's initial memory.
structure CallerLayout (base : Addr) (s : CPU) where
  parser : FiniteParserPlacement base (workLayout s)
  curve : CurvePlacement base (workLayout s)
  sign : SignRoom base (workLayout s)
  z : ZAccess base (workLayout s)
  negate : NegPlacement (negEntry base (workLayout s))

theorem advance_parser (h : FiniteParserPlacement base s) (st : Stable s t)
    (sp : t.reg 2#5 = s.reg 2#5) : Nonempty (FiniteParserPlacement base t) := by
  have w : finiteParserWorking t = finiteParserWorking s := by rw [finiteParserWorking, finiteParserWorking, sp]
  exact ⟨{
    room := by rw [sp]; exact h.room
    upper := by rw [sp]; exact h.upper
    stackAlign := by rw [sp]; exact h.stackAlign
    workingRead := by rw [w]; exact fun p hit => st.keeps_read p _ (h.workingRead p hit)
    workingWrite := by rw [w]; exact fun p hit => st.keeps_write p _ (h.workingWrite p hit)
    imageValid := h.imageValid
    image := fun i => (st.keeps_executable_image (h.image i) (h.executable i)).1
    executable := fun i => st.keeps_exec _ _ (h.executable i)
    codeAlign := h.codeAlign, multiplyAlign := h.multiplyAlign, returnAlign := h.returnAlign
    radixAlign := h.radixAlign, parserAlign := h.parserAlign, constantAlign := h.constantAlign
    radixValid := h.radixValid, parserValid := h.parserValid, constantValid := h.constantValid
    imageApart := by rw [w]; exact h.imageApart
    radixApart := by rw [w]; exact h.radixApart
    parserApart := by rw [w]; exact h.parserApart
    constantApart := by rw [w]; exact h.constantApart
    radixRead := fun p hit => st.keeps_read p _ (h.radixRead p hit)
    parserRead := fun p hit => st.keeps_read p _ (h.parserRead p hit)
    constantRead := fun p hit => st.keeps_read p _ (h.constantRead p hit)
    radixReadonly := by rw [st.permissions]; exact h.radixReadonly
    parserReadonly := by rw [st.permissions]; exact h.parserReadonly
    constantReadonly := by rw [st.permissions]; exact h.constantReadonly
    radix := by rw [st.readonly_limbs _ h.radixReadonly]; exact h.radix
    parser := (st.readonly_limbs _ h.parserReadonly).trans h.parser
    constants := (st.readonly_limbs _ (fun i hi => h.constantReadonly i (by omega))).trans h.constants
    inverse := (st.readonly_extra _ h.constantReadonly).trans h.inverse }⟩

theorem Stable.enter (st : Stable s t) (base : Addr) (site : CallSite) :
    Stable (entered site base s) (entered site base t) :=
  st.memory (entered_effect site base s).memory (entered_effect site base t).memory

theorem CurvePlacement.advance (h : CurvePlacement base s) (st : Stable s t)
    (sp : t.reg 2#5 = s.reg 2#5) : CurvePlacement base t := by
  have addStable : Stable {s with pc := base + 0x164#64} {t with pc := base + 0x164#64} :=
    st.memory rfl rfl
  refine ⟨⟨by rw [sp]; exact h.limits.below, by rw [sp]; exact h.limits.above⟩,
    h.square.advance (square_same base sp) (st.enter base .square),
    h.cube.advance (cube_same base sp) (st.enter base .cube),
    h.add.advance (add_same base (s := {t with pc := base + 0x164#64})
      (t := {s with pc := base + 0x164#64}) sp rfl) (addStable.enter base .add), ?_⟩
  obtain ⟨x, y, z, l, _⟩ := root_arguments base s
  obtain ⟨a, b, c, d, _⟩ := root_arguments base t
  exact RootPlacement.advance h.root (st.enter base .sqrt) (a.trans (sp.trans x.symm))
    (d.trans l.symm) (b.trans ((congrArg (· + 192#64) sp).trans y.symm))
    (c.trans ((congrArg (· + 96#64) sp).trans z.symm))

theorem sign_advance (h : SignRoom base s) (st : Stable s t)
    (sp : t.reg 2#5 = s.reg 2#5) : SignRoom base t := by
  obtain ⟨x, y, z, l, _⟩ := sign_arguments base s
  obtain ⟨a, b, c, d, _⟩ := sign_arguments base t
  exact SignPlacement.advance h (st.enter base .sign) (a.trans (sp.trans x.symm))
    (d.trans l.symm) (by rw [b, sp, y]) (by rw [c, sp, z])

theorem CallerLayout.start (h : CallerLayout base s) (pc : s.pc = base)
    (mem : CallerMemory s) (ready : WrapperReady base s) (one : OneLiteral base s)
    (write : OutputWritable s) : Nonempty (SerialStart base s) := by
  obtain ⟨stack, _, output, _, memory⟩ := finite_entry_state s
  have sp : (finiteEntry s).reg 2#5 = (workLayout s).reg 2#5 := by
    rw [stack]; simp (config := {decide := true}) [workLayout, CPU.reg, CPU.put]
  have dst : (finiteEntry s).reg 18#5 = (workLayout s).reg 18#5 := by
    rw [output]; simp (config := {decide := true}) [workLayout, CPU.reg, CPU.put]
  have prologue := capture_linked s pc ready.image ready.grants (caller_save_grants mem)
  have st : Stable (workLayout s) (finiteEntry s) := prologue.stable.memory rfl memory
  obtain ⟨parser⟩ := advance_parser h.parser st sp
  exact ⟨⟨⟨pc, mem, ready, parser⟩, one, h.curve.advance st sp, sign_advance h.sign st sp,
    h.z.advance st sp, h.negate.advance (st.enter base .negate) (neg_same base sp dst), write⟩⟩

#print axioms advance_parser
#print axioms Stable.enter
#print axioms CurvePlacement.advance
#print axioms sign_advance
#print axioms CallerLayout.start

end Crypto.BlsG2Uncompress.RISCV64
