import Proofs.BlsSimpleSwu.RISCVSignGeometry

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 3200000
namespace Crypto.BlsSimpleSwu.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Region)
open Crypto.BlsFp2Sgn0.RISCV64 (AmbientInvocation inputRegion outputRegion stackRegion constantPool imageRegion)
open Crypto.BlsFp2Sgn0.RISCV64 renaming scope → signScope

variable {base : Addr} {s : CPU} {y : Bool}

def signInvocation (c : Invocation base) (p : SignReady base c.cpu s y) :
    AmbientInvocation (signAt base) := by
  let e := entered (signSite y) base s
  have call := entered_effect (signSite y) base s
  have ctx : Context c.cpu e := entered_context (c := c) (signSite y) p.context
  have g : SignGeometry base c.cpu e y := sign_geometry p
  have pc : e.pc = signAt base := by rw [show e.pc = _ from call.pc]; cases y <;> rfl
  have sp : e.reg 2#5 = workingStack c.cpu := call.stack.trans p.cursor.stack
  have code (i : BlsFp2Sgn0.RISCV64.Image) :
      i.address (signAt base) = (Image.sign i).address c.cpu := by
    change _ = i.address (signAt c.cpu.pc); rw [c.pc]
  have extent (i : BlsFp2Sgn0.RISCV64.Image) :
      imageRegion (signAt base) i = codeArea c.cpu (.sign i) := by
    rw [imageRegion,code]; rfl
  have tab : constantPool (signAt base) = literalArea c.cpu .signModulus := by
    change _ = constantPool (signAt c.cpu.pc); rw [c.pc]
  have dest {q : Addr} (m : (outputRegion e).Contains q) : (frame c.cpu).Contains q := by
    rw [g.dst] at m; exact sign_inside c y m
  have spill {q : Addr} (m : (stackRegion e).Contains q) : (frame c.cpu).Contains q := by
    rw [g.child] at m; exact child_frame c 400 (by decide) m
  have mem : e.mem = s.mem := call.memory
  refine {
    cpu := e
    pc := pc
    images := by intro i; rw [code]; exact ctx.encoded (c := c) (.sign i)
    imageValid := by intro i; rw [extent]; exact c.validCode _
    executable := by intro i; rw [code]; exact (ctx.placed (c := c) (.sign i)).executable
    imageAlign := by intro i; rw [code]; exact c.alignedCode (.sign i)
    stackAlign := by rw [sp]; exact working_aligned c
    returnAlign := by rw [show e.reg 1#5 = _ from call.link]; exact aligned_return c _
    outputAlign := by rw [g.dst]; exact sign_aligned c y
    inputAlign := by rw [g.src]; exact operand_aligned c _
    constantsAlign := by rw [tab]; exact (c.literals _).aligned
    stackRoom := by rw [sp]; have := working_available c; omega
    stackValid := by rw [g.child]; exact child_valid c _ (by decide)
    inputValid := by rw [g.src]; exact Operand.valid (layout_valid c.toResources) _
    outputValid := by rw [g.dst]; exact sign_valid c _
    constantsValid := by rw [tab]; exact (c.literals _).extent
    stackOutput := by rw [g.child,g.dst]; exact sign_stack c y
    scopeSeparated := ?_
    readInput := by rw [g.src]; exact operand_read c ctx _
    readConstants := by rw [tab]; exact fun q hit => ctx.read q _ (c.readLiteral _ q hit)
    readStack := fun q m => ctx.read q _ (c.readFrame q (spill m))
    writeStack := fun q m => ctx.write q _ (c.writeFrame q (spill m))
    writeOutput := fun q m => ctx.write q _ (c.writeFrame q (dest m))
    lowCanonical := by rw [(sign_coefficients e).1,g.src,mem]; exact p.canonical.1
    highCanonical := by rw [(sign_coefficients e).2,g.src,mem]; exact p.canonical.2
    constants := ?_
    inverse := ?_
  }
  · intro q shared own
    have inside := own.elim dest spill
    rcases shared with ⟨i,hit⟩ | lit | src
    · rw [extent] at hit
      exact c.separated q (.inr inside) (.inr (.inl ⟨_,hit⟩))
    · rw [tab] at lit
      exact c.separated q (.inr inside) (.inr (.inr ⟨_,lit⟩))
    · rw [g.src] at src
      rcases own with bit | child
      · rw [g.dst] at bit
        cases y
        · exact c.separated q (.inr inside) (.inl src)
        · exact slot_bit_disjoint c 6 true q ⟨src,bit⟩
      · rw [g.child] at child
        exact child_apart c 400 (by decide) _ q ⟨child,src⟩
  · rw [tab]
    exact (Context.literal_words c ctx .signModulus (by change 48 ≤ 56; decide)).trans
      (c.constants.directModulus _ (by simp))
  · rw [tab]
    exact (Context.literal_word c ctx .signModulus 48 (by change 48+8 ≤ 56; decide)).trans
      (c.constants.mulInverse _ (by simp))

theorem sign_entry (c : Invocation base) (p : SignReady base c.cpu s y) :
    (signInvocation c p).cpu = entered (signSite y) base s := rfl

#print axioms sign_entry

end Crypto.BlsSimpleSwu.RISCV64
