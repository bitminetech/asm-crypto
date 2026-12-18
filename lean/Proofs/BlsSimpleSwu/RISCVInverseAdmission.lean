import Proofs.BlsSimpleSwu.RISCVInverseGeometry

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 4500000
namespace Crypto.BlsSimpleSwu.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Region)
open Crypto.BlsFp2Inverse (inputArea outputArea)
open Crypto.BlsFp2Inverse.RISCV64 renaming layout → invLayout, frame → invFrame

variable {base : Addr} {s : CPU} {op : Inversion}

theorem operand_protected (c : Invocation base) (a : Operand) (p : Addr)
    (h : (a.region (layout c.cpu)).Contains p) : (scope c.cpu).protected p := by
  cases a with
  | input => exact .inl (.inl h)
  | work i => exact .inr (.inr (slot_inside c i h))
  | coeff i =>
    exact .inl (.inr (.inr ⟨.table,coeff_inside (layout_valid c.toResources) i h⟩))

def inverseInvocation (c : Invocation base) (h : InverseReady base c.cpu s op) :
    BlsFp2Inverse.RISCV64.Invocation (inverseAt base) := by
  let e := entered op.site base s
  have call := entered_effect op.site base s
  have ctx : Context c.cpu e := entered_context (c := c) op.site h.context
  have geo : InverseGeometry base c.cpu e op := inverse_geometry h
  have valid := layout_valid c.toResources
  have pc : e.pc = inverseAt base := by
    rw [show e.pc = _ from call.pc]
    cases op <;> rfl
  have sp : e.reg 2#5 = workingStack c.cpu := call.stack.trans h.cursor.stack
  have code (i : BlsFp2Inverse.RISCV64.Image) :
      BlsFp2Inverse.RISCV64.codeBase (inverseAt base) i = (Image.inverse i).address c.cpu := by
    change _ = BlsFp2Inverse.RISCV64.codeBase (inverseAt c.cpu.pc) i
    rw [c.pc]
  have inverseCode (i : BlsFp2Inverse.RISCV64.Image) :
      BlsFp2Inverse.RISCV64.codeArea (inverseAt base) i = codeArea c.cpu (.inverse i) := by
    rw [BlsFp2Inverse.RISCV64.codeArea,code]; rfl
  have table (p : Addr) (hit : BlsFp2Inverse.RISCV64.constants (inverseAt base) p) :
      (scope c.cpu).shared p := .inr (.inr (inverse_constants c hit))
  have image (i : BlsFp2Inverse.RISCV64.Image) (p : Addr)
      (hit : (BlsFp2Inverse.RISCV64.codeArea (inverseAt base) i).Contains p) :
      (scope c.cpu).shared p := .inr (.inl ⟨.inverse i,inverseCode i ▸ hit⟩)
  have dest (p : Addr) (hit : (outputArea (invLayout e)).Contains p) :=
    slot_inside c op.target (p := p) (geo.dst ▸ hit)
  have child (p : Addr) (hit : (invFrame e).Contains p) :=
    child_frame c 1248 (by decide) (p := p) (geo.scratch ▸ hit)
  have inside (p : Addr) (hit : (BlsFp2Inverse.RISCV64.scope (inverseAt base) e).exclusive p) :
      (scope c.cpu).exclusive p := .inr (hit.elim (dest p) (child p))
  have apart : (inputArea (invLayout e)).Disjoint (outputArea (invLayout e)) := by
    rw [geo.src,geo.dst]
    exact fun p m => Operand.distinct valid op.separate p ⟨m.2,m.1⟩
  have off (a : Operand) : (a.region (layout c.cpu)).Disjoint (invFrame e) := by
    rw [geo.scratch]
    exact fun p m => child_apart c 1248 (by decide) a p ⟨m.2,m.1⟩
  have offSrc : (inputArea (invLayout e)).Disjoint (invFrame e) := by rw [geo.src]; exact off _
  have offDst : (outputArea (invLayout e)).Disjoint (invFrame e) := by rw [geo.dst]; exact off _
  have atBase : inverseAt base = inverseAt c.cpu.pc := by rw [c.pc]
  refine {
    cpu := e
    pc := pc
    encoded := ?_
    placement := ?_
    alignedCode := ?_
    returnAligned := by change ((entered op.site base s).reg 1#5).toNat % 2 = 0; rw [call.link]; exact aligned_return c _
    stackAligned := by change (e.reg 2#5).toNat % 16 = 0; rw [sp]; exact working_aligned c
    stackAvailable := by change 1248 ≤ (e.reg 2#5).toNat; rw [sp]; have := working_available c; omega
    stackRAM := by rw [geo.scratch]; exact child_ram c 1248 (by decide) (by decide)
    input := by rw [geo.src]; exact operand_ram c _
    output := by rw [geo.dst]; exact operand_ram c _
    exponent := by rw [atBase]; exact c.literals .invExponent
    one := by rw [atBase]; exact c.literals .invOne
    pool := by rw [atBase]; exact c.literals .invModulus
    addPool := by rw [atBase]; exact c.literals .invAdd
    negPool := by rw [atBase]; exact c.literals .invNeg
    inputOutput := apart
    inputStack := offSrc
    outputStack := offDst
    separated := ?_
    readInput := by rw [geo.src]; exact operand_read c ctx _
    readOutput := by rw [geo.dst]; exact operand_read c ctx _
    writeOutput := fun p hit => ctx.write p _ (c.writeFrame p (dest p hit))
    readStack := fun p hit => ctx.read p _ (c.readFrame p (child p hit))
    writeStack := fun p hit => ctx.write p _ (c.writeFrame p (child p hit))
    readConstants := ?_
    exponentMatch := ?_
    oneMatch := ?_
    poolMatch := ?_
    addMatch := ?_
    negMatch := ?_
    inverseMatch := ?_
    inputReduced := ?_
    ambient := scope c.cpu
    permissions := ctx.grants (c := c)
    ambientIncludes := ?_
    ambientConstantReadOnly := fun p hit ex => c.separated p ex (table p hit)
  }
  · intro i; rw [code]; exact ctx.encoded (c := c) (.inverse i)
  · intro i; rw [code]; exact ctx.placed (c := c) (.inverse i)
  · intro i; rw [code]; exact c.alignedCode (.inverse i)
  · intro p ex hit
    rcases hit with ⟨i,m⟩ | m | m
    · exact c.separated p (inside p ex) (image i p m)
    · exact c.separated p (inside p ex) (table p m)
    · exact ex.elim (fun d => apart p ⟨m,d⟩) (fun f => offSrc p ⟨m,f⟩)
  · intro p hit
    obtain ⟨k,m⟩ := inverse_constants c hit
    exact ctx.read p _ (c.readLiteral k p m)
  · rw [atBase]
    exact (congrArg BlsFpNeg.Words.value (Context.literal_words c ctx .invExponent
      (by change 48 ≤ 48; decide))).trans c.constants.invExponent
  · rw [atBase]
    exact (congrArg BlsFpNeg.Words.value (Context.literal_words c ctx .invOne
      (by change 48 ≤ 48; decide))).trans c.constants.invOne
  · rw [atBase]
    exact (Context.literal_words c ctx .invModulus (by change 48 ≤ 56; decide)).trans
      (c.constants.directModulus _ (by simp))
  · rw [atBase]
    exact (Context.literal_words c ctx .invAdd (by change 48 ≤ 48; decide)).trans
      (c.constants.directModulus _ (by simp))
  · rw [atBase]
    exact (Context.literal_words c ctx .invNeg (by change 48 ≤ 48; decide)).trans
      (c.constants.directModulus _ (by simp))
  · rw [atBase]
    exact (Context.literal_word c ctx .invModulus 48 (by change 48+8 ≤ 56; decide)).trans
      (c.constants.mulInverse _ (by simp))
  · have mem : e.mem = s.mem := call.memory
    have src : (invLayout e).input = op.lhs.addr (layout c.cpu) := congrArg Region.base geo.src
    rw [mem,src]; exact h.canonical
  · intro p hit
    rcases hit with (⟨i,m⟩ | m | m) | ex
    · exact .inl (image i p m)
    · exact .inl (table p m)
    · rw [geo.src] at m
      exact operand_protected c _ _ m
    · exact .inr (inside p ex)

#print axioms operand_protected

end Crypto.BlsSimpleSwu.RISCV64
