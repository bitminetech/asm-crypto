import Proofs.BlsSimpleSwu.RISCVWindows
import Proofs.BlsFp2SquareStandard.RISCVEqual

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 4800000
namespace Crypto.BlsSimpleSwu.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Region)
open Crypto.BlsFp6Mul (reduced)
open Crypto.HMACSHA256 (regionSlice)
open Crypto.BlsFp2SquareStandard.RISCV64 (stack destination constants extent)

inductive Square where
  | input | scaled

def Square.site : Square → CallSite
  | .input => .squareU
  | .scaled => .squareZ

def Square.source : Square → Operand
  | .input => .input
  | .scaled => .work 1

def Square.target : Square → Fin 9
  | .input => 0
  | .scaled => 2

theorem Square.separate (op : Square) : Operand.work op.target ≠ op.source := by
  cases op <;> decide

variable {base : Addr} {s : CPU} {op : Square}

structure SquareReady (base : Addr) (origin current : CPU) (op : Square) : Prop extends
    LocalState base origin current op.site.start where
  canonical : reduced (read (layout origin) current.mem op.source)

theorem square_source {origin : CPU} (h : SquareReady base origin s op) :
    BlsFp2SquareStandard.RISCV64.input (entered op.site base s) = op.source.region (layout origin) := by
  change Region.mk ((entered op.site base s).reg 10#5) 96 = _
  rw [(entered_effect op.site base s).first]
  cases op <;> simp [Square.site, Square.source, CallSite.first, h.cursor.stack,
    h.cursor.inputPointer, Operand.region, layout, Layout.inputArea,
    Layout.workArea, regionSlice]

theorem square_target {origin : CPU} (h : SquareReady base origin s op) :
    BlsFp2SquareStandard.RISCV64.destination (entered op.site base s) = (.work op.target : Operand).region (layout origin) := by
  change Region.mk ((entered op.site base s).reg 11#5) 96 = _
  rw [(entered_effect op.site base s).second]
  cases op <;> simp [Square.site, Square.target, CallSite.second, h.cursor.stack,
     Operand.region, layout,
    Layout.workArea, regionSlice]

theorem square_stack {origin : CPU} (h : SquareReady base origin s op) :
    stack (entered op.site base s) = childArea origin 384 := by
  change Region.mk ((entered op.site base s).reg 2#5 - 384#64) 384 = _
  rw [(entered_effect op.site base s).stack, h.cursor.stack, ← child_base origin 384 (by decide)]
  rfl

def squareResources (c : Invocation base) (h : SquareReady base c.cpu s op) :
    BlsFp2SquareStandard.RISCV64.Resources (squareAt base) := by
  let e := entered op.site base s
  have a := entered_effect op.site base s
  have start : e.pc = squareAt base := by
    rw [show e.pc = _ from a.pc]
    cases op <;> rfl
  have address : e.pc = squareAt c.cpu.pc := by rw [c.pc]; exact start
  have ctx : Context c.cpu e := entered_context (c := c) op.site h.context
  have code (i : BlsFp2SquareStandard.RISCV64.Image) : i.addr e = (Image.square i).address c.cpu := by
    cases i <;> simp only [BlsFp2SquareStandard.RISCV64.Image.addr, address] <;> rfl
  have codeAreaEq (i : BlsFp2SquareStandard.RISCV64.Image) : extent e i = codeArea c.cpu (.square i) := by
    rw [extent, code]; rfl
  have pool (k : BlsFp2SquareStandard.Operation) : constants e k = literalArea c.cpu (.square k) := by
    cases k <;> simp only [constants, address] <;> rfl
  have valid := layout_valid c.toResources
  have dest := square_target h
  have scratchEq := square_stack h
  have destInside (p : Addr) (hit : (destination e).Contains p) :=
    slot_inside c op.target (p := p) (dest ▸ hit)
  have scratchInside (p : Addr) (hit : (stack e).Contains p) :=
    child_frame c 384 (by decide) (p := p) (scratchEq ▸ hit)
  have pair := child_windows c ctx 384 (by decide) (by decide)
  have mem : e.mem = s.mem := a.memory
  refine {
    cpu := e
    pc := start
    placed := ⟨?_, ?_, ?_⟩
    grants := ⟨?_, ?_, ?_, ?_, ?_⟩
    codeValid := by intro i; rw [codeAreaEq]; exact c.validCode _
    constantValid := by intro k; rw [pool]; exact (c.literals _).extent
    inputValid := by rw [square_source h]; exact Operand.valid valid _
    resultValid := by rw [dest]; exact Operand.valid valid _
    stackValid := by rw [scratchEq]; exact child_valid c 384 (by decide)
    stackSepCode := by intro i; rw [codeAreaEq]; exact frame_code c _ scratchInside _
    stackSepPool := by intro k; rw [pool]; exact frame_literal c _ scratchInside _
    stackSepResult := by rw [scratchEq,dest]; exact child_apart c 384 (by decide) _
    resultSepCode := by intro i; rw [codeAreaEq]; exact frame_code c _ destInside _
    resultSepPool := by intro k; rw [pool]; exact frame_literal c _ destInside _
    stackSepInput := by rw [scratchEq,square_source h]; exact child_apart c 384 (by decide) _
    inputAlias := by rw [dest,square_source h]; exact Operand.distinct valid op.separate
    inputCanonical := by rw [square_source h,mem]; exact h.canonical
    alignedInput := by rw [square_source h]; exact operand_aligned c _
    alignedStack := by
      change ((entered op.site base s).reg 2#5).toNat % 16 = 0
      rw [a.stack,h.cursor.stack]; exact working_aligned c
    alignedReturn := by
      change ((entered op.site base s).reg 1#5).toNat % 2 = 0
      rw [a.link]; exact aligned_return c _
    alignedResult := by rw [dest]; exact operand_aligned c _
    modulusValue := ?_
    negInverseValue := ?_
  }
  · intro i
    rw [code]
    exact ctx.encoded (c := c) (.square i)
  · intro i
    rw [code]
    exact (ctx.placed (c := c) (.square i)).executable
  · intro i
    rw [code]
    exact c.alignedCode (.square i)
  · rw [square_source h]; exact operand_window c ctx _
  · intro k
    rw [pool]; exact literal_window c ctx _
  · rw [dest]; exact target_window c ctx _
  · rw [scratchEq]; exact pair.1
  · rw [scratchEq]; exact pair.2
  · intro k
    rw [pool]
    exact (Context.literal_words c ctx (.square k) (by cases k <;> first | exact (show 48 ≤ 48 by decide) | exact (show 48 ≤ 56 by decide))).trans (c.constants.square k)
  · rw [pool]
    exact (Context.literal_word c ctx (.square .multiply) 48 (by change 48 + 8 ≤ 56; decide)).trans
      (c.constants.mulInverse _ (by simp))

#print axioms Square.separate
#print axioms square_source
#print axioms square_target
#print axioms square_stack

end Crypto.BlsSimpleSwu.RISCV64
