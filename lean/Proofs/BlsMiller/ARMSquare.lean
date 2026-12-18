import Proofs.BlsMiller.ARMCall
import Proofs.BlsFp2SquareStandard.ARMEqual
import Proofs.BlsFp2SquareStandard.ARMTrace

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000
namespace Crypto.BlsMiller.ARM64.square

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)
open Crypto.BlsFp6Mul.ARM64 (keepPlatform)
open Crypto.AES128CTR.ARM64 (RegisterFrame)
open Crypto.BlsG2Double.ARM64 (aligned_sub)
open Crypto.BlsFp2Mul (pairRegion)
open Crypto.BlsFp2SquareStandard.ARM64 (LocalInvocation layout stack complete CallRun full_run public_trace)
open Arm64 (State)

private theorem square_preserved {base : Word}
    {c : BlsFp2SquareStandard.ARM64.LocalInvocation base} {out : Arm64.State}
    (facts : BlsFp2SquareStandard.ARM64.NativeResult c out) :
    RegisterFrame keepPlatform c.cpu out := by
  refine ⟨?_, facts.platform.vectors, facts.platform.fpsr, facts.platform.threadPointer⟩
  intro r held
  have bounds : 18 ≤ r.toNat ∧ r.toNat ≤ 29 := of_decide_eq_true held
  by_cases first : r.toNat = 18
  · exact facts.platform.regs r (by simpa [BlsFp2SquareStandard.ARM64.keepPlatform] using first)
  by_cases last : r.toNat = 29
  · have same : r = 29#5 := BitVec.eq_of_toNat_eq last
    subst r
    exact facts.saved 0
  · let i : Fin 12 := ⟨r.toNat - 17, by omega⟩
    have eq : Crypto.HMACSHA256.ARM64.savedRegister i.val = .gpr r := by
      unfold Crypto.HMACSHA256.ARM64.savedRegister
      have nz : i.val ≠ 0 := by dsimp [i]; omega
      have no : i.val ≠ 1 := by dsimp [i]; omega
      rw [if_neg nz, if_neg no]
      congr 1
      have same : 17 + i.val = r.toNat := by dsimp [i]; omega
      rw [same, BitVec.ofNat_toNat]
      simp
    simpa only [eq] using facts.saved i

variable {base : Word} {s t : State} {l : Layout} {own : Nat} {lhs rhs dest : Slot} {k : Bool}

def invocation (c : Call k base l own s ⟨.square,lhs,rhs,dest⟩) :
    LocalInvocation (anchor k base .square) := by
  have b := c.ctx.bounds
  have v := b.space.valid
  have inputArea : pairRegion (layout s).input = l.slot lhs := by
    change (⟨s.readReg64 .x0,96⟩ : Region) = _
    rw [show s.readReg64 .x0 = (l.slot lhs).base from c.first]
    rfl
  have outputArea : pairRegion (layout s).output = l.slot dest := by
    change (⟨s.readReg64 .x1,96⟩ : Region) = _
    rw [show s.readReg64 .x1 = (l.slot dest).base from c.output]
    rfl
  have frame : stack s = below l 320 0 := c.frame 320
  have fit : 320 + 0 ≤ l.spill.bytes := Nat.le_trans (by decide) b.room
  have sp : s.sp &&& 15#64 = 0#64 := beq_iff_eq.mp c.sp
  exact {
    cpu := s
    pc := c.pc
    live := c.live
    map := fun image => c.ctx.code (.square image)
    codesValid := fun image => b.codeValid (.square image)
    inputValid := by rw [inputArea]; exact Layout.slot_valid v c.ports.left
    outputValid := by rw [outputArea]; exact Layout.slot_valid v c.ports.output
    stackValid := by rw [frame]; exact b.space.below_valid fit (by decide)
    poolValid := b.squareValid
    stackInput := by rw [frame,inputArea]; exact b.space.below_slot fit (by decide) c.ports.left
    stackOutput := by rw [frame,outputArea]; exact b.space.below_slot fit (by decide) c.ports.output
    stackCode := fun i => by rw [frame]; exact b.space.below_fixed fit (by decide) (b.codeFixed (.square i))
    outputCode := fun i => by rw [outputArea]; exact c.fixed (b.codeFixed (.square i))
    stackPool := fun op => by rw [frame]; exact b.space.below_fixed fit (by decide) (b.squareFixed op)
    outputPool := fun op => by rw [outputArea]; exact c.fixed (b.squareFixed op)
    shares := by rw [outputArea,inputArea]; exact c.ports.leftSep
    readInput := by rw [inputArea]; exact c.ctx.memory.read_slot c.ports.left c.leftRead
    writeOutput := by rw [outputArea]; exact c.ctx.memory.write_slot c.ports.output c.ports.writable
    readStack := by rw [frame]; exact (c.ctx.memory.below fit (by decide)).1
    writeStack := by rw [frame]; exact (c.ctx.memory.below fit (by decide)).2
    readPool := c.ctx.readSquare
    inputCanonical := by
      change BlsFp6Mul.reduced (BlsFp6Neg.readFp2 s.mem (s.readReg64 .x0)).values
      rw [show s.readReg64 .x0 = (l.slot lhs).base from c.first]
      exact c.operands.left
    modulus := c.ctx.squareModulus
    inverse := c.ctx.squareInverse
    spAligned := c.sp
    saveAligned := aligned_sub _ _ sp (by decide)
    leafAligned := aligned_sub _ _ sp (by decide)
    returnAligned := c.link
    inputAligned := by
      change (pairRegion (layout s).input).base.toNat % 8 = 0
      rw [inputArea]
      exact b.aligned.slot lhs
    outputAligned := by
      change (pairRegion (layout s).output).base.toNat % 8 = 0
      rw [outputArea]
      exact b.aligned.slot dest
  }

theorem execution (c : Call k base l own s ⟨.square,lhs,rhs,dest⟩) :
    ∃ es, Returns k base l s ⟨.square,lhs,rhs,dest⟩ es (complete s) ∧
      CallRun (anchor k base .square) s es := by
  obtain ⟨es,run,facts,route,frame⟩ := full_run (invocation c)
  have left : (layout s).input = (l.slot lhs).base := c.first
  have output : (layout s).output = (l.slot dest).base := c.output
  refine ⟨es,⟨lift_square run,c.ports.effect ?_ ?_,facts.returns,facts.live,facts.stack,
    square_preserved facts⟩,route⟩
  · have h := facts.value
    change (BlsFp6Neg.readFp2 (complete s).mem (layout s).output).values =
      BlsFp2SquareStandard.ethlibReference (BlsFp6Neg.readFp2 s.mem (layout s).input).bytes at h
    rw [output,left] at h
    have valid := operand_valid c.operands.left
    exact h.trans (BlsFp2SquareStandard.ethlib_agreement _ valid.1 valid.2)
  · intro p spill work
    apply frame p
    rintro (hit | hit)
    · apply work
      change (pairRegion (layout s).output).Contains p at hit
      rw [pairRegion,output] at hit
      exact hit
    · have f : stack s = below l 320 0 := c.frame 320
      change (stack s).Contains p at hit
      rw [f] at hit
      exact spill (c.ctx.bounds.space.below_spill
        (Nat.le_trans (by decide) c.ctx.bounds.room) (by decide) p hit)

theorem events {es fs : Trace} (a : Call k base l own s ⟨.square,lhs,rhs,dest⟩)
    (b : Call k base l own t ⟨.square,lhs,rhs,dest⟩)
    (one : CallRun (anchor k base .square) s es) (two : CallRun (anchor k base .square) t fs)
    (link : s.readReg64 .lr = t.readReg64 .lr) : es = fs :=
  public_trace (invocation a) (invocation b)
    ⟨a.pc.trans b.pc.symm,a.stack.trans b.stack.symm,a.first.trans b.first.symm,
      a.output.trans b.output.symm,link⟩ one two

#print axioms invocation

#print axioms execution
#print axioms events

end Crypto.BlsMiller.ARM64.square
