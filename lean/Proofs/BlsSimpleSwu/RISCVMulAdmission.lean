import Proofs.BlsSimpleSwu.RISCVWindows
import Proofs.BlsFp2MulStandard.RISCVEqual

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 4800000
namespace Crypto.BlsSimpleSwu.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Region)
open Crypto.BlsFp6Mul (reduced)
open Crypto.HMACSHA256 (regionSlice)
open Crypto.BlsFp2MulStandard.RISCV64 (stack destination constants extent)

inductive Times where
  | scale | timesA | exceptionX | ratio | normalX | secondX

def Times.site : Times → CallSite
  | .scale => .scale
  | .timesA => .timesA
  | .exceptionX => .exceptionX
  | .ratio => .ratio
  | .normalX => .normalX
  | .secondX => .secondX

def Times.lhs : Times → Operand
  | .scale => .coeff 2
  | .timesA => .coeff 2
  | .exceptionX => .coeff 1
  | .ratio => .work 4
  | .normalX => .work 8
  | .secondX => .work 1

def Times.rhs : Times → Operand
  | .scale => .work 0
  | .timesA => .coeff 0
  | .exceptionX => .work 8
  | .ratio => .work 7
  | .normalX => .work 7
  | .secondX => .work 3

def Times.target : Times → Fin 9
  | .scale => 1
  | .timesA => 7
  | .exceptionX => 3
  | .ratio => 8
  | .normalX => 3
  | .secondX => 5

theorem Times.separate (op : Times) :
    Operand.work op.target ≠ op.lhs ∧ Operand.work op.target ≠ op.rhs := by
  cases op <;> decide

variable {base : Addr} {s : CPU} {op : Times}

structure MulReady (base : Addr) (origin current : CPU) (op : Times) : Prop extends
    LocalState base origin current op.site.start where
  lhs : reduced (read (layout origin) current.mem op.lhs)
  rhs : reduced (read (layout origin) current.mem op.rhs)

theorem mul_lhs {origin : CPU} (h : MulReady base origin s op) :
    BlsFp2MulStandard.RISCV64.leftInput (entered op.site base s) = op.lhs.region (layout origin) := by
  change Region.mk ((entered op.site base s).reg 10#5) 96 = _
  rw [(entered_effect op.site base s).first]
  cases op <;> simp [Times.site, Times.lhs, CallSite.first, h.cursor.stack, h.cursor.table,
     Operand.region, layout,  Layout.tableArea,
    Layout.workArea, regionSlice]

theorem mul_rhs {origin : CPU} (h : MulReady base origin s op) :
    BlsFp2MulStandard.RISCV64.rightInput (entered op.site base s) = op.rhs.region (layout origin) := by
  change Region.mk ((entered op.site base s).reg 11#5) 96 = _
  rw [(entered_effect op.site base s).second]
  cases op <;> simp [Times.site, Times.rhs, CallSite.second, h.cursor.stack, h.cursor.table,
     Operand.region, layout,  Layout.tableArea,
    Layout.workArea, regionSlice]

theorem mul_target {origin : CPU} (h : MulReady base origin s op) :
    BlsFp2MulStandard.RISCV64.destination (entered op.site base s) = (.work op.target : Operand).region (layout origin) := by
  change Region.mk ((entered op.site base s).reg 12#5) 96 = _
  rw [(entered_effect op.site base s).third]
  cases op <;> simp [Times.site, Times.target, CallSite.third, h.cursor.stack,
     Operand.region, layout,
    Layout.workArea, regionSlice]

theorem mul_stack {origin : CPU} (h : MulReady base origin s op) :
    stack (entered op.site base s) = childArea origin 304 := by
  change Region.mk ((entered op.site base s).reg 2#5 - 304#64) 304 = _
  rw [(entered_effect op.site base s).stack, h.cursor.stack, ← child_base origin 304 (by decide)]
  rfl

def mulResources (c : Invocation base) (h : MulReady base c.cpu s op) :
    BlsFp2MulStandard.RISCV64.Resources (mulAt base) := by
  let e := entered op.site base s
  have a := entered_effect op.site base s
  have start : e.pc = mulAt base := by
    rw [show e.pc = _ from a.pc]
    cases op <;> rfl
  have address : e.pc = mulAt c.cpu.pc := by rw [c.pc]; exact start
  have ctx : Context c.cpu e := entered_context (c := c) op.site h.context
  have code (i : BlsFp2MulStandard.RISCV64.Image) : i.addr e = (Image.multiply i).address c.cpu := by
    cases i <;> simp only [BlsFp2MulStandard.RISCV64.Image.addr, address] <;> rfl
  have codeAreaEq (i : BlsFp2MulStandard.RISCV64.Image) : extent e i = codeArea c.cpu (.multiply i) := by
    rw [extent, code]; rfl
  have pool (k : BlsFp2MulStandard.Operation) : constants e k = literalArea c.cpu (.multiply k) := by
    cases k <;> simp only [constants, address] <;> rfl
  have valid := layout_valid c.toResources
  have dest := mul_target h
  have scratchEq := mul_stack h
  have destInside (p : Addr) (hit : (destination e).Contains p) :=
    slot_inside c op.target (p := p) (dest ▸ hit)
  have scratchInside (p : Addr) (hit : (stack e).Contains p) :=
    child_frame c 304 (by decide) (p := p) (scratchEq ▸ hit)
  have pair := child_windows c ctx 304 (by decide) (by decide)
  have mem : e.mem = s.mem := a.memory
  refine {
    cpu := e
    pc := start
    placed := ⟨?_, ?_, ?_⟩
    grants := ⟨ ?_, ?_, ?_, ?_, ?_, ?_⟩
    codeValid := by intro i; rw [codeAreaEq]; exact c.validCode _
    constantValid := by intro k; rw [pool]; exact (c.literals _).extent
    leftValid := by rw [mul_lhs h]; exact Operand.valid valid _
    rightValid := by rw [mul_rhs h]; exact Operand.valid valid _
    resultValid := by rw [dest]; exact Operand.valid valid _
    stackValid := by rw [scratchEq]; exact child_valid c 304 (by decide)
    stackSepCode := by intro i; rw [codeAreaEq]; exact frame_code c _ scratchInside _
    stackSepPool := by intro k; rw [pool]; exact frame_literal c _ scratchInside _
    stackSepResult := by rw [scratchEq,dest]; exact child_apart c 304 (by decide) _
    resultSepCode := by intro i; rw [codeAreaEq]; exact frame_code c _ destInside _
    resultSepPool := by intro k; rw [pool]; exact frame_literal c _ destInside _
    stackSepLeft := by rw [scratchEq,mul_lhs h]; exact child_apart c 304 (by decide) _
    outputLeft := by rw [dest,mul_lhs h]; exact Operand.distinct valid (op.separate.1)
    leftCanonical := by rw [mul_lhs h,mem]; exact h.lhs
    alignedLeft := by rw [mul_lhs h]; exact operand_aligned c _
    stackSepRight := by rw [scratchEq,mul_rhs h]; exact child_apart c 304 (by decide) _
    outputRight := by rw [dest,mul_rhs h]; exact Operand.distinct valid (op.separate.2)
    rightCanonical := by rw [mul_rhs h,mem]; exact h.rhs
    alignedRight := by rw [mul_rhs h]; exact operand_aligned c _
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
    exact ctx.encoded (c := c) (.multiply i)
  · intro i
    rw [code]
    exact (ctx.placed (c := c) (.multiply i)).executable
  · intro i
    rw [code]
    exact c.alignedCode (.multiply i)
  · rw [mul_lhs h]; exact operand_window c ctx _
  · rw [mul_rhs h]; exact operand_window c ctx _
  · intro k
    rw [pool]; exact literal_window c ctx _
  · rw [dest]; exact target_window c ctx _
  · rw [scratchEq]; exact pair.1
  · rw [scratchEq]; exact pair.2
  · intro k
    rw [pool]
    exact (Context.literal_words c ctx (.multiply k) (by cases k <;> first | exact (show 48 ≤ 48 by decide) | exact (show 48 ≤ 56 by decide))).trans (c.constants.multiply k)
  · rw [pool]
    exact (Context.literal_word c ctx (.multiply .multiply) 48 (by change 48 + 8 ≤ 56; decide)).trans
      (c.constants.mulInverse _ (by simp))

#print axioms Times.separate
#print axioms mul_lhs
#print axioms mul_rhs
#print axioms mul_target
#print axioms mul_stack

end Crypto.BlsSimpleSwu.RISCV64
