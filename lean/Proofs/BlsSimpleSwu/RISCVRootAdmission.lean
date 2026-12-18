import Proofs.BlsSimpleSwu.RISCVCurve
import Proofs.BlsG2Uncompress.RISCVRootCall

set_option autoImplicit false
set_option maxRecDepth 27000
set_option maxHeartbeats 3500000
namespace Crypto.BlsSimpleSwu.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Region)
open Crypto.BlsFp2Sqrt.RISCV64 (inputArea outputArea constants codeBase)
open Crypto.BlsFp2Sqrt.RISCV64 renaming frame → rootFrame, scope → rootScope

variable {base : Addr} {s : CPU} {second : Bool}

def rootSite (second : Bool) : CallSite := if second then .rootTwo else .rootOne

structure RootReady (base : Addr) (origin current : CPU) (second : Bool) : Prop extends
    LocalState base origin current (rootSite second).start where
  canonical : BlsFp6Mul.reduced (read (layout origin) current.mem (.work 4))

structure RootGeometry (base : Addr) (origin e : CPU) : Prop where
  src : inputArea e = (Operand.work 4).region (layout origin)
  dst : outputArea e = (Operand.work 6).region (layout origin)
  scratch : rootFrame e = childArea origin 1424

theorem root_geometry {origin : CPU} (p : RootReady base origin s second) :
    RootGeometry base origin (entered (rootSite second) base s) := by
  let e := entered (rootSite second) base s
  have call := entered_effect (rootSite second) base s
  constructor
  · change Region.mk (e.reg 10#5) 96 = _
    rw [show e.reg 10#5 = _ from call.first]
    cases second <;> exact congrArg (fun p => Region.mk (p + 384#64) 96) p.cursor.stack
  · change Region.mk (e.reg 11#5) 96 = _
    rw [show e.reg 11#5 = _ from call.second]
    cases second <;> exact congrArg (fun p => Region.mk (p + 576#64) 96) p.cursor.stack
  · change Region.mk (e.reg 2#5 - 1424#64) 1424 = _
    rw [show e.reg 2#5 = _ from call.stack,p.cursor.stack,← child_base origin 1424 (by decide)]
    rfl

theorem root_constants (c : Invocation base) {p : Addr} (m : constants (sqrtAt base) p) :
    ∃ k, (literalArea c.cpu k).Contains p := by
  have eq := congrArg sqrtAt c.pc.symm
  rw [eq] at m
  rcases m with m | m | m | m | m | m
  · exact ⟨.rootExponent,m⟩
  · exact ⟨.rootHalf,m⟩
  · exact ⟨.rootInverseExponent,m⟩
  · exact ⟨.rootOne,m⟩
  · exact ⟨.rootModulus,m⟩
  · exact ⟨.rootDirect,m⟩

def rootResources (c : Invocation base) (h : RootReady base c.cpu s second) :
    BlsFp2Sqrt.RISCV64.Resources (sqrtAt base) := by
  let site := rootSite second
  let e := entered site base s
  have call := entered_effect site base s
  have ctx : Context c.cpu e := entered_context (c := c) site h.context
  have g : RootGeometry base c.cpu e := root_geometry h
  have v := layout_valid c.toResources
  have code (i : BlsFp2Sqrt.RISCV64.Image) :
      codeBase (sqrtAt base) i = (Image.sqrt i).address c.cpu := by
    change _ = codeBase (sqrtAt c.cpu.pc) i
    rw [c.pc]
  have pc : e.pc = sqrtAt base := by
    rw [show e.pc = _ from call.pc]
    cases second <;> rfl
  have sp : e.reg 2#5 = workingStack c.cpu := call.stack.trans h.cursor.stack
  have dest {p : Addr} (m : (outputArea e).Contains p) : (frame c.cpu).Contains p := by
    rw [g.dst] at m; exact slot_inside c 6 m
  have spill {p : Addr} (m : (rootFrame e).Contains p) : (frame c.cpu).Contains p := by
    rw [g.scratch] at m; exact child_frame c 1424 (by decide) m
  have inside (p : Addr) (m : (rootScope (sqrtAt base) e).exclusive p) : (frame c.cpu).Contains p :=
    m.elim spill dest
  have atBase := congrArg sqrtAt c.pc.symm
  refine {
    cpu := e
    pc := pc
    encoded := by intro i; rw [code]; exact ctx.encoded (c := c) (.sqrt i)
    placed := by intro i; rw [code]; exact ctx.placed (c := c) (.sqrt i)
    alignedCode := by intro i; rw [code]; exact c.alignedCode (.sqrt i)
    alignedReturn := by change (e.reg 1#5).toNat % 2 = 0; rw [show e.reg 1#5 = _ from call.link]; exact aligned_return c _
    stackAligned := by change (e.reg 2#5).toNat % 16 = 0; rw [sp]; exact working_aligned c
    stackAvailable := by change 1424 ≤ (e.reg 2#5).toNat; rw [sp]; have := working_available c; omega
    stackRAM := by rw [g.scratch]; exact child_ram c 1424 (by decide) (by decide)
    input := by rw [g.src]; exact operand_ram c _
    output := by rw [g.dst]; exact operand_ram c _
    exponent := by rw [atBase]; exact c.literals .rootExponent
    half := by rw [atBase]; exact c.literals .rootHalf
    inverseLiteral := by rw [atBase]; exact c.literals .rootInverseExponent
    one := by rw [atBase]; exact c.literals .rootOne
    direct := by rw [atBase]; exact c.literals .rootDirect
    pool := by rw [atBase]; exact c.literals .rootModulus
    outputInput := by rw [g.dst,g.src]; exact Operand.distinct v (by decide)
    stackInput := by rw [g.scratch,g.src]; exact child_apart c _ (by decide) _
    stackOutput := by rw [g.scratch,g.dst]; exact child_apart c _ (by decide) _
    separated := ?_
    readInput := by rw [g.src]; exact operand_read c ctx _
    writeOutput := fun _ p m => ctx.write p _ (c.writeFrame p (dest m))
    readStack := fun p m => ctx.read p _ (c.readFrame p (spill m))
    writeStack := fun p m => ctx.write p _ (c.writeFrame p (spill m))
    readConstants := ?_
    canonicalInput := by rw [g.src,show e.mem = s.mem from call.memory]; exact h.canonical
    exponentValue := ?_
    halfValue := ?_
    inversePower := ?_
    oneValue := ?_
    directModulus := ?_
    modulusValue := ?_
    inverseValue := ?_
  }
  · intro p own share
    rcases share with ⟨i,m⟩ | m | ⟨m,_⟩
    · have eq : BlsFp2Sqrt.RISCV64.codeArea (sqrtAt base) i = codeArea c.cpu (.sqrt i) := by
        rw [BlsFp2Sqrt.RISCV64.codeArea,code]; rfl
      rw [eq] at m
      exact c.separated p (.inr (inside p own)) (.inr (.inl ⟨_,m⟩))
    · exact c.separated p (.inr (inside p own)) (.inr (.inr (root_constants c m)))
    · rw [g.src] at m
      rcases own with a|a
      · rw [g.scratch] at a; exact child_apart c 1424 (by decide) _ p ⟨a,m⟩
      · rw [g.dst] at a; exact Operand.distinct v (i := 6) (a := .work 4) (by decide) p ⟨a,m⟩
  · intro p m
    obtain ⟨k,hit⟩ := root_constants c m
    exact ctx.read p _ (c.readLiteral k p hit)
  · rw [atBase]
    exact (congrArg BlsFpNeg.Words.value (Context.literal_words c ctx .rootExponent (Nat.le_refl 48))).trans
      c.constants.exponent
  · rw [atBase]
    exact (congrArg BlsFpNeg.Words.value (Context.literal_words c ctx .rootHalf (Nat.le_refl 48))).trans
      c.constants.half
  · rw [atBase]
    exact (congrArg BlsFpNeg.Words.value (Context.literal_words c ctx .rootInverseExponent (Nat.le_refl 48))).trans
      c.constants.inverseExponent
  · rw [atBase]
    exact (congrArg BlsFpNeg.Words.value (Context.literal_words c ctx .rootOne (Nat.le_refl 48))).trans
      c.constants.rootOne
  · rw [atBase]
    exact (Context.literal_words c ctx .rootDirect (by change 48 ≤ 48; decide)).trans
      (c.constants.directModulus _ (by simp))
  · rw [atBase]
    exact (Context.literal_words c ctx .rootModulus (by change 48 ≤ 56; decide)).trans
      (c.constants.directModulus _ (by simp))
  · rw [atBase]
    exact (Context.literal_word c ctx .rootModulus 48 (by change 48+8 ≤ 56; decide)).trans
      (c.constants.mulInverse _ (by simp))

#print axioms root_geometry
#print axioms root_constants

end Crypto.BlsSimpleSwu.RISCV64
