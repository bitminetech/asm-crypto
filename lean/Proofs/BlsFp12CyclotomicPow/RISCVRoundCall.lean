import Proofs.BlsFp12CyclotomicPow.RISCVChildRun
set_option maxHeartbeats 3800000


set_option autoImplicit false
set_option maxRecDepth 18000

namespace Crypto.BlsFp12CyclotomicPow.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg Access Instruction reg_put reg_advance)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.BlsFp12Mul (values element toFp12 fromFp12)
open Crypto.BlsFp12CyclotomicPow.ARM64 (values_recover values_canonical)
open EthLib.Cryptography.Bls (Fp12)


open Crypto.BlsFp12Conjugate (slices_disjoint slice_inside)
open Crypto.BlsFp12MulStandard.RISCV64.Ambient.Pow (recover clipped Outcome)

def Child.limit : Child → Nat
  | .square => BlsFp12CyclotomicSquareStandard.RISCV64.instructionBound
  | .multiply => BlsFp12MulStandard.RISCV64.instructionBound

theorem anchor_public {s t : CPU} (same : SamePublic s t) (k : Child) : k.address s = k.address t := by
  cases k
  · exact congrArg (· + BitVec.ofInt 64 riscvSquareDelta) same.pc
  · exact congrArg (· + BitVec.ofInt 64 riscvMultiplyDelta) same.pc

private theorem full_square {base : Addr} {c : BlsFp12CyclotomicSquareStandard.RISCV64.Invocation base}
    {s t : CPU} {events} (path : BlsFp12CyclotomicSquareStandard.RISCV64.Native c s events t) :
    BlsFp12CyclotomicSquareStandard.RISCV64.FullPath c.cpu s events t := by
  induction path with
  | nil => exact .nil _
  | @segment i _ _ _ _ run => exact .segment (i := i) run
  | append _ _ first last => exact .append first last

theorem fixed_of_kept {s t : CPU} (h : BlsFp12CyclotomicSquareStandard.RISCV64.Kept s t) :
    Fixed s t := by
  intro r hr
  have subset : ∀ r : Reg, r ∈ untouched → r ∈ BlsFp12CyclotomicSquareStandard.RISCV64.AbiRegs := by decide +kernel
  exact h r (subset r hr)

section
open Crypto.BlsFp12CyclotomicSquareStandard.RISCV64 (inputValue outputValue)

noncomputable def squareCall {base : Addr} (c : Invocation base) {s child : CPU} {a : Fp12}
    (h : Prepared c.cpu s child .square a) : BlsFp12CyclotomicSquareStandard.RISCV64.Invocation (Child.address .square c.cpu) :=
  square_invocation c child h.loc h.facts h.first h.second (values_canonical _ _ a h.value)

theorem squarePost {base : Addr} (c : Invocation base) {s child out : CPU} {a : Fp12}
    (h : Prepared c.cpu s child .square a) {events : List (List Access)}
    (run : BlsFp12CyclotomicSquareStandard.RISCV64.FullPath child child events out)
    (result : BlsFp12CyclotomicSquareStandard.RISCV64.SerialResult (squareCall c h) out) :
    Path c.cpu child events out ∧ CallResult c.cpu s out .square (a.cyclotomicSquare) := by
  have acc := h.value
  have value := result.value
  have input : BlsFp12CyclotomicSquareStandard.decode (inputValue child) = a := by
    change values child.mem (resultRegion c.cpu).base = _ at acc
    have reg : child.reg 10#5 = (resultRegion c.cpu).base := h.first
    rw [← reg] at acc
    exact values_recover _ _ a acc
  change outputValue child out = BlsFp12CyclotomicSquareStandard.reference (inputValue child) at value
  rw [BlsFp12CyclotomicSquareStandard.reference,input] at value
  have dst : child.reg 11#5 = (scratch c.cpu).base := h.second
  change values out.mem (child.reg 11#5) = _ at value
  rw [dst] at value
  have output : BlsFp12CyclotomicSquareStandard.RISCV64.outputArea child = scratch c.cpu := by
    change (⟨child.reg 11#5,576⟩ : Region) = _
    rw [dst]
    rfl
  have frame := result.frame
  change ∀ p, ¬(BlsFp12CyclotomicSquareStandard.RISCV64.frame child).Contains p → ¬(BlsFp12CyclotomicSquareStandard.RISCV64.outputArea child).Contains p → out.mem.cells p = child.mem.cells p at frame
  rw [output] at frame
  have loc : child.pc = (squareAnchor c.cpu).pc := h.loc
  have path : Path c.cpu child events out := by
    simpa only [List.append_nil] using Path.square loc (squareCall c h).mapped run (fixed_of_kept result.regs) (.nil out)
  refine ⟨path,⟨h.facts.ctx.keep path ?_ ?_,(result.regs 9#5 (by decide)).trans h.ptr.dst,
    (result.regs 18#5 (by decide)).trans h.ptr.src,(result.regs 19#5 (by decide)).trans h.ptr.exponent,
    result.stack.trans h.ptr.sp⟩,result.returns.trans h.continuation,(result.regs 20#5 (by decide)).trans h.count,value⟩
  · intro p awayStack awayResult
    apply frame p
    · rw [squareStack_slice h.facts.sp]
      exact fun hit => awayStack (slice_inside _ 1264 1840 c.stackValid (by change _ ≤ 3728; decide) (by decide) p hit)
    · exact fun hit => awayStack (scratch_inside c p hit)
  · intro p saved
    apply frame p
    · rw [squareStack_slice h.facts.sp]
      exact fun h => slices_disjoint _ 1264 1840 3680 48 c.stackValid (by decide)
        (by change 3680 + 48 ≤ 3728; decide) (by decide) (by decide) p ⟨h,saved⟩
    · exact fun h => slices_disjoint _ 3104 576 3680 48 c.stackValid (by decide)
        (by change 3680 + 48 ≤ 3728; decide) (by decide) (by decide) p ⟨h,saved⟩

private theorem square_pair {x y : Addr} (c : BlsFp12CyclotomicSquareStandard.RISCV64.Invocation x) (d : BlsFp12CyclotomicSquareStandard.RISCV64.Invocation y)
    (eq : x = y) (same : BlsFp12CyclotomicSquareStandard.RISCV64.Public c.cpu d.cpu) :
    ∃ outL outR trace, trace.length ≤ BlsFp12CyclotomicSquareStandard.RISCV64.instructionBound ∧
      BlsFp12CyclotomicSquareStandard.RISCV64.Native c c.cpu trace outL ∧
      BlsFp12CyclotomicSquareStandard.RISCV64.Native d d.cpu trace outR ∧
      BlsFp12CyclotomicSquareStandard.RISCV64.SerialResult c outL ∧ BlsFp12CyclotomicSquareStandard.RISCV64.SerialResult d outR := by
  subst y
  exact BlsFp12CyclotomicSquareStandard.RISCV64.paired c d same
end

section
open Crypto.BlsFp12MulStandard.RISCV64 (inputValue outputValue otherValue)

noncomputable def multiplyCall {base : Addr} (c : Invocation base) {s child : CPU} {a : Fp12}
    (h : Prepared c.cpu s child .multiply a) : BlsFp12MulStandard.RISCV64.Ambient.Call (Child.address .multiply c.cpu) :=
  multiply_invocation c child h.loc h.facts h.first h.second (h.third rfl) (values_canonical _ _ a h.value)

theorem multiplyPost {base : Addr} (c : Invocation base) {s child out : CPU} {a : Fp12}
    (h : Prepared c.cpu s child .multiply a) {events : List (List Access)}
    (run : BlsFp12MulStandard.RISCV64.FullPath child child events out)
    (result : Outcome (multiplyCall c h) out) :
    Path c.cpu child events out ∧ CallResult c.cpu s out .multiply (a * baseValue c.cpu) := by
  have acc := h.value
  have value := result.value
  have input : toFp12 (inputValue child) = a := by
    change values child.mem (scratch c.cpu).base = _ at acc
    have reg : child.reg 10#5 = (scratch c.cpu).base := h.first
    rw [← reg] at acc
    exact values_recover _ _ a acc
  have other : otherValue child = element c.cpu.mem (baseRegion c.cpu).base := by
    change element child.mem (child.reg 11#5) = _
    have reg : child.reg 11#5 = (baseRegion c.cpu).base := h.second
    rw [reg,h.facts.ctx.baseValue c]
  change outputValue child out = fromFp12 (toFp12 (inputValue child) * toFp12 (otherValue child)) at value
  rw [input,other] at value
  have dst : child.reg 12#5 = (resultRegion c.cpu).base := h.third rfl
  change values out.mem (child.reg 12#5) = _ at value
  rw [dst] at value
  have output : BlsFp12MulStandard.RISCV64.outputArea child = resultRegion c.cpu := by
    change (⟨child.reg 12#5,576⟩ : Region) = _
    rw [dst]
    rfl
  have frame := result.frame
  change ∀ p, ¬(BlsFp12MulStandard.RISCV64.frame child).Contains p → ¬(BlsFp12MulStandard.RISCV64.outputArea child).Contains p → out.mem.cells p = child.mem.cells p at frame
  rw [output] at frame
  have loc : child.pc = (multiplyAnchor c.cpu).pc := h.loc
  have path : Path c.cpu child events out := by
    simpa only [List.append_nil] using Path.multiply loc (multiplyCall c h).mapped run (fixed_of_kept result.regs) (.nil out)
  refine ⟨path,⟨h.facts.ctx.keep path ?_ ?_,(result.regs 9#5 (by decide)).trans h.ptr.dst,
    (result.regs 18#5 (by decide)).trans h.ptr.src,(result.regs 19#5 (by decide)).trans h.ptr.exponent,
    result.stack.trans h.ptr.sp⟩,result.returns.trans h.continuation,(result.regs 20#5 (by decide)).trans h.count,value⟩
  · intro p awayStack awayResult
    apply frame p
    · rw [multiplyStack_slice h.facts.sp]
      exact fun hit => awayStack (slice_inside _ 0 3104 c.stackValid (by change _ ≤ 3728; decide) (by decide) p hit)
    · exact awayResult
  · intro p saved
    apply frame p
    · rw [multiplyStack_slice h.facts.sp]
      exact fun h => slices_disjoint _ 0 3104 3680 48 c.stackValid (by decide)
        (by change 3680 + 48 ≤ 3728; decide) (by decide) (by decide) p ⟨h,saved⟩
    · exact fun h => c.stackResult p ⟨savedArea_inside c p saved,h⟩

private theorem multiply_pair {x y : Addr} (c : BlsFp12MulStandard.RISCV64.Invocation x) (d : BlsFp12MulStandard.RISCV64.Invocation y)
    (eq : x = y) (same : BlsFp12MulStandard.RISCV64.Public c.cpu d.cpu) :
    ∃ outL outR trace, trace.length ≤ BlsFp12MulStandard.RISCV64.instructionBound ∧
      BlsFp12MulStandard.RISCV64.Native c c.cpu trace outL ∧
      BlsFp12MulStandard.RISCV64.Native d d.cpu trace outR ∧
      BlsFp12MulStandard.RISCV64.SerialResult c outL ∧ BlsFp12MulStandard.RISCV64.SerialResult d outR := by
  subst y
  exact BlsFp12MulStandard.RISCV64.paired c d same
end

theorem args_public (k : Child) {s t : CPU} (pc : s.pc = t.pc) : observations k.args s = observations k.args t := by
  cases k
  · change [[Access.fetch s.pc 2], [Access.fetch (s.pc + 2#64) 2]] = _
    rw [pc]
    rfl
  · change [[Access.fetch s.pc 2], [Access.fetch (s.pc + 2#64) 2], [Access.fetch (s.pc + 2#64 + 2#64) 2]] = _
    rw [pc]
    rfl


structure BeforeCall (start s : CPU) (k : Child) (i : Fin 64) (a : Fp12) : Prop where
  state : Running start s
  pc : s.pc = start.pc + BitVec.ofNat 64 k.argsOffset
  count : s.reg 20#5 = BitVec.ofNat 64 i.val
  value : values s.mem (k.src start).base = fromFp12 a

theorem call_pair {x y : Addr} (c : Invocation x) (d : Invocation y) (same : SamePublic c.cpu d.cpu)
    {s t : CPU} {k : Child} {i : Fin 64} {a b : Fp12}
    (left : BeforeCall c.cpu s k i a) (right : BeforeCall d.cpu t k i b) :
    ∃ u v events, events.length ≤ 4 + k.limit ∧ Path c.cpu s events u ∧
      Path d.cpu t events v ∧ CallResult c.cpu s u k (k.apply a (baseValue c.cpu)) ∧
      CallResult d.cpu t v k (k.apply b (baseValue d.cpu)) := by
  obtain ⟨l,lp,lh⟩ := prepare c s k a left.state left.pc left.value
  obtain ⟨r,rp,rh⟩ := prepare d t k b right.state right.pc right.value
  have pc : s.pc = t.pc := by rw [left.pc,right.pc,same.pc]
  have head : callTrace c.cpu s k = callTrace d.cpu t k := by
    unfold callTrace
    rw [args_public k pc, same.pc]
  rw [← head] at rp
  have front : (callTrace c.cpu s k).length ≤ 4 := by
    simp only [callTrace,List.length_append, observations_length,List.length_cons,List.length_nil]
    cases k <;> decide
  have temp : (scratch c.cpu).base = (scratch d.cpu).base := by rw [scratch_base,scratch_base,same.stack]
  have sp : l.reg 2#5 = r.reg 2#5 := lh.facts.sp.trans (temp.trans rh.facts.sp.symm)
  have ret : l.reg 1#5 = r.reg 1#5 := by rw [lh.continuation,rh.continuation,same.pc]
  cases k with
  | square =>
    obtain ⟨u,v,e,bound,ln,rn,la,ra⟩ := square_pair (squareCall c lh) (squareCall d rh)
      (anchor_public same .square) ⟨lh.first.trans (same.result.trans rh.first.symm),lh.second.trans (temp.trans rh.second.symm),sp,ret⟩
    obtain ⟨lrun,lpost⟩ := squarePost c lh (full_square ln) la
    obtain ⟨rrun,rpost⟩ := squarePost d rh (full_square rn) ra
    refine ⟨_,_,_,?_,lp.append lrun,rp.append rrun,lpost,rpost⟩
    rw [List.length_append]
    exact Nat.add_le_add front bound
  | multiply =>
    obtain ⟨u,v,e,bound,ln,rn,la,ra⟩ := multiply_pair (clipped (multiplyCall c lh)) (clipped (multiplyCall d rh))
      (anchor_public same .multiply) ⟨lh.first.trans (temp.trans rh.first.symm), lh.second.trans (same.operand.trans rh.second.symm),
      (lh.third rfl).trans (same.result.trans (rh.third rfl).symm),sp,ret⟩
    obtain ⟨_,leftRun,leftPost⟩ := recover (multiplyCall c lh) ln la
    obtain ⟨_,rightRun,rightPost⟩ := recover (multiplyCall d rh) rn ra
    obtain ⟨lrun,lpost⟩ := multiplyPost c lh leftRun leftPost
    obtain ⟨rrun,rpost⟩ := multiplyPost d rh rightRun rightPost
    refine ⟨_,_,_,?_,lp.append lrun,rp.append rrun,lpost,rpost⟩
    rw [List.length_append]
    exact Nat.add_le_add front bound

end Crypto.BlsFp12CyclotomicPow.RISCV64
