import Proofs.BlsSimpleSwu.RISCVCurveGeometry

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 3200000
namespace Crypto.BlsSimpleSwu.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice_valid)
open Crypto.BlsFpPow.RISCV64.Standard (Window)
open Crypto.BlsSwuG.RISCV64 (inputArea outputArea arithmeticPool constants)
open Crypto.BlsSwuG.RISCV64 renaming frame → curveFrame, scope → curveScope

variable {base : Addr} {s origin : CPU} {second : Bool}

theorem curve_address (pc : s.pc = curveAt origin.pc) (i : BlsSwuG.RISCV64.Image) :
    i.address s = (Image.curve i).address origin := by
  cases i with
  | wrapper => exact pc
  | multiply j =>
    cases j <;> simp only [BlsSwuG.RISCV64.Image.address,BlsFp2MulStandard.RISCV64.Image.addr,
      BlsSwuG.RISCV64.anchor,pc] <;> rfl
  | add j =>
    cases j <;> simp only [BlsSwuG.RISCV64.Image.address,BlsFp2AddStandard.RISCV64.ImageId.addr,
      BlsSwuG.RISCV64.anchor,pc] <;> rfl

theorem curve_pool (pc : s.pc = curveAt origin.pc) (op : BlsFp2MulStandard.Operation) :
    arithmeticPool s op = literalArea origin (.curve op) := by
  cases op <;> simp only [arithmeticPool,BlsFp2MulStandard.RISCV64.constants,
    BlsSwuG.RISCV64.anchor,pc] <;> rfl

def curveInvocation (c : Invocation base) (h : CurveReady base c.cpu s second) :
    BlsSwuG.RISCV64.Invocation (curveAt base) := by
  let site := curveSite second
  let e := entered site base s
  have call := entered_effect site base s
  have ctx : Context c.cpu e := entered_context (c := c) site h.context
  have geo : CurveGeometry c.cpu e := curve_geometry c h
  have code := curve_address geo.pc
  have pool := curve_pool geo.pc
  have sp : e.reg 2#5 = workingStack c.cpu := call.stack.trans h.cursor.stack
  have v := layout_valid c.toResources
  have dest {p : Addr} (m : (outputArea e).Contains p) : (frame c.cpu).Contains p := by
    rw [geo.dst] at m; exact slot_inside c 4 m
  have spill {p : Addr} (m : (curveFrame e).Contains p) : (frame c.cpu).Contains p := by
    rw [geo.scratch] at m; exact local_inside c.toResources 0 1552 (by decide) m
  have inside (p : Addr) (m : (curveScope e).exclusive p) : (frame c.cpu).Contains p :=
    m.elim dest spill
  have image (i : BlsSwuG.RISCV64.Image) (p : Addr) (m : (i.region e).Contains p) :
      (scope c.cpu).shared p := by
    have eq : i.region e = codeArea c.cpu (.curve i) := by
      rw [BlsSwuG.RISCV64.Image.region,code]; rfl
    rw [eq] at m; exact .inr (.inl ⟨_,m⟩)
  have table (p : Addr) (m : constants e p) : (scope c.cpu).shared p := by
    obtain ⟨op,hit⟩ := m
    rw [pool] at hit; exact .inr (.inr ⟨_,hit⟩)
  have srcOut (b : Bool) : (inputArea e b).Disjoint (outputArea e) := by
    rw [geo.dst]
    cases b
    · rw [geo.src]; exact Operand.distinct v (by decide)
    · rw [geo.constants]
      exact fun p m => c.separated p (.inr (slot_inside c 4 m.2))
        (.inr (.inr ⟨.table,curve_table_inside c m.1⟩))
  have srcStack (b : Bool) : (inputArea e b).Disjoint (curveFrame e) := by
    cases b
    · rw [geo.src, geo.scratch]
      exact fun p m => Operand.apart v (.work 5) p ⟨m.2,m.1⟩
    · rw [geo.constants]
      exact fun p m => c.separated p (.inr (spill m.2))
        (.inr (.inr ⟨.table,curve_table_inside c m.1⟩))
  refine {
    cpu := e
    pc := geo.pc.trans (congrArg curveAt c.pc)
    mapped := ⟨?_,?_,?_⟩
    placement := ?_
    returnAligned := by change (e.reg 1#5).toNat % 2 = 0; rw [show e.reg 1#5 = _ from call.link]; exact aligned_return c _
    stackAligned := by change (e.reg 2#5).toNat % 16 = 0; rw [sp]; exact working_aligned c
    stackAvailable := by change 1552 ≤ (e.reg 2#5).toNat; rw [sp]; exact working_available c
    stackRAM := by rw [geo.scratch]; exact child_ram c 1552 (by decide) (by decide)
    input := ?_
    output := by rw [geo.dst]; exact operand_ram c _
    arithmetic := by intro op; rw [pool]; exact c.literals _
    arithmeticMatch := ?_
    arithmeticInverse := ?_
    inputOutput := srcOut
    inputStack := srcStack
    outputStack := by
      rw [geo.dst,geo.scratch]
      exact fun p m => Operand.apart v (.work 4) p ⟨m.2,m.1⟩
    separated := ?_
    readInput := ?_
    readOutput := fun p hit => ctx.read p _ (c.readFrame p (dest hit))
    writeOutput := fun p hit => ctx.write p _ (c.writeFrame p (dest hit))
    readStack := fun p hit => ctx.read p _ (c.readFrame p (spill hit))
    writeStack := fun p hit => ctx.write p _ (c.writeFrame p (spill hit))
    readConstants := ?_
    parameters := curve_parameters c h
    ambient := scope c.cpu
    ambientIncludes := ?_
    ambientConstantReadOnly := fun p m owned => c.separated p owned (table p m)
    permissions := ctx.grants (c := c)
  }
  · intro i; rw [code]; exact ctx.encoded (c := c) (.curve i)
  · intro i; rw [code]; exact (ctx.placed (c := c) (.curve i)).executable
  · intro i; rw [code]; exact c.alignedCode (.curve i)
  · intro i; rw [code]; exact ctx.placed (c := c) (.curve i)
  · intro b; cases b
    · rw [geo.src]; exact operand_ram c _
    · rw [geo.constants]
      refine ⟨regionSlice_valid _ 0 192 (c.literals .table).extent (by change 192 ≤ 288; decide),?_,?_⟩
      · rw [curve_table_base]; exact (c.literals .table).aligned
      · rw [curve_table_base]
        have r := (c.literals .table).ram.offset (k := 0) (size := 192) (by change 192 ≤ 288; decide) (by decide)
        change Crypto.RISCV64.SailPort.RAMWindow ((literalArea c.cpu .table).base + 0#64) 192 at r
        rw [BitVec.add_zero] at r; exact r
  · intro op; rw [pool]
    exact (Context.literal_words c ctx (.curve op) (by cases op <;> first | exact Nat.le_refl 48 | exact (by decide : 48 ≤ 56))).trans (c.constants.curve op)
  · rw [pool]
    exact (Context.literal_word c ctx (.curve .multiply) 48 (by change 48+8 ≤ 56; decide)).trans
      (c.constants.mulInverse _ (by simp))
  · intro p own shared
    rcases shared with ⟨i,hit⟩ | tab | ⟨b,hit⟩
    · exact c.separated p (.inr (inside p own)) (image i p hit)
    · exact c.separated p (.inr (inside p own)) (table p tab)
    · exact own.elim (fun m => srcOut b p ⟨hit,m⟩) (fun m => srcStack b p ⟨hit,m⟩)
  · intro b p m; cases b
    · rw [geo.src] at m; exact operand_read c ctx _ p m
    · rw [geo.constants] at m; exact ctx.read p _ (c.readLiteral .table p (curve_table_inside c m))
  · rintro p ⟨op,hit⟩
    rw [pool] at hit; exact ctx.read p _ (c.readLiteral _ p hit)
  · intro p m
    rcases m with (⟨i,m⟩ | m | ⟨b,m⟩) | m
    · exact .inl (image i p m)
    · exact .inl (table p m)
    · cases b
      · rw [geo.src] at m; exact operand_protected c _ p m
      · rw [geo.constants] at m; exact .inl (.inr (.inr ⟨.table,curve_table_inside c m⟩))
    · exact .inr (.inr (inside p m))

#print axioms curve_address
#print axioms curve_pool

end Crypto.BlsSimpleSwu.RISCV64
