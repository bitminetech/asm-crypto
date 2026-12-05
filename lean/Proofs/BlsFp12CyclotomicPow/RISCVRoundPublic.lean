import Proofs.BlsFp12CyclotomicPow.RISCVRounds
import Proofs.BlsFp12CyclotomicSquare.RISCVEqual
import Proofs.BlsFp12Mul.RISCVEqual

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3500000

namespace Crypto.BlsFp12CyclotomicPow.RISCV64

open Crypto.RISCV64 (CPU Addr Access)

theorem args_public (k : Child) {s t : CPU} (pc : s.pc = t.pc) : observations k.args s = observations k.args t := by
  cases k
  · change [[Access.fetch s.pc 2], [Access.fetch (s.pc + 2#64) 2]] = _
    rw [pc]
    rfl
  · change [[Access.fetch s.pc 2], [Access.fetch (s.pc + 2#64) 2], [Access.fetch (s.pc + 2#64 + 2#64) 2]] = _
    rw [pc]
    rfl

theorem test_public {s t : CPU} (pc : s.pc = t.pc) :
    observations bitCode s = observations bitCode t := by
  change [[Access.fetch s.pc 4], [Access.fetch (s.pc + 4#64) 4], [Access.fetch (s.pc + 4#64 + 4#64) 4]] = _
  rw [pc]
  rfl

theorem latch_public (top : Bool) {s t : CPU} (pc : s.pc = t.pc) :
    observations (loopLatch top) s = observations (loopLatch top) t := by
  cases top <;>
    change [[Access.fetch s.pc 2], [Access.fetch (s.pc + 2#64) 4]] = _ <;> rw [pc] <;> rfl

theorem CallTrace.public {start other s t : CPU} {kind : Child} {e f : List (List Access)}
    (one : CallTrace start s kind e) (two : CallTrace other t kind f)
    (same : SamePublic start other) (pc : s.pc = t.pc) : e = f := by
  obtain ⟨p, ep, hereA, factsA, linkA, rhsA, traceA, rfl⟩ := one.observed
  obtain ⟨q, eq, hereB, factsB, linkB, rhsB, traceB, rfl⟩ := two.observed
  have childPC : p.pc = q.pc := by
    rw [hereA, hereB]
    cases kind <;> simp [Child.address, squareAnchor, multiplyAnchor, same.pc]
  have childSP : p.reg 2#5 = q.reg 2#5 := by rw [factsA.sp, factsB.sp, savedArea_base, savedArea_base, same.stack]
  have dst : p.reg 10#5 = q.reg 10#5 := by rw [factsA.dst, factsB.dst, same.result]
  have src : p.reg 11#5 = q.reg 11#5 := by rw [factsA.left, factsB.left, same.result]
  have ret : p.reg 1#5 = q.reg 1#5 := by rw [linkA, linkB, same.pc]
  have trace : ep = eq := by
    cases kind
    · exact SquareTrace.public traceA traceB ⟨childPC, childSP, dst, src, ret⟩
    · have rhs : p.reg 12#5 = q.reg 12#5 := by rw [rhsA rfl, rhsB rfl, same.operand]
      exact MultiplyTrace.public traceA traceB ⟨childPC, childSP, dst, src, rhs, ret⟩
  rw [args_public kind pc, same.pc, trace]

def childCount : Child → Nat
  | .square => BlsFp12CyclotomicSquare.RISCV64.traceCount
  | .multiply => BlsFp12Mul.RISCV64.traceCount

theorem CallTrace.length {start before : CPU} {kind : Child} {events : List (List Access)}
    (h : CallTrace start before kind events) :
    events.length = kind.args.length + 1 + childCount kind := by
  obtain ⟨_, _, _, _, _, _, trace, rfl⟩ := h.observed
  simp only [List.length_append, List.length_singleton, observations_length]
  congr 1
  cases kind
  · obtain ⟨_, _, _, child⟩ := (show SquareTrace _ _ from trace).trace
    exact BlsFp12CyclotomicSquare.RISCV64.trace_count child
  · obtain ⟨_, _, _, child⟩ := (show MultiplyTrace _ _ from trace).trace
    exact BlsFp12Mul.RISCV64.trace_count child

def roundBound : Nat := squareArgs.length + multiplyArgs.length + bitCode.length + (loopLatch false).length + 2 +
  childCount .square + childCount .multiply

theorem RoundTrace.length {start s : CPU} {i : Fin 64} {events : List (List Access)}
    (h : RoundTrace start s i events) : events.length ≤ roundBound := by
  obtain ⟨_, _, se, pe, _, sq, _, mul, _, rfl⟩ := h.observed
  have bound : pe.length ≤ multiplyArgs.length + 1 + childCount .multiply := by
    cases bit : (exponent start).getLsbD i.val
    · simp only [optionalProduct, bit, Bool.false_eq_true, if_false] at mul
      rw [mul]
      exact Nat.zero_le _
    · simp only [optionalProduct, bit, if_true] at mul
      exact mul.length.le
  have squareLen := sq.length
  change se.length = squareArgs.length + 1 + childCount .square at squareLen
  simp only [List.length_append, observations_length, squareLen, roundBound]
  omega

theorem RoundTrace.public {start other s t : CPU} {i : Fin 64} {e f : List (List Access)}
    (one : RoundTrace start s i e) (two : RoundTrace other t i f)
    (same : SamePublic start other) (pc : s.pc = t.pc) : e = f := by
  obtain ⟨a, x, se, pe, apc, sqA, testPCa, mulA, xpc, rfl⟩ := one.observed
  obtain ⟨b, y, sf, pf, bpc, sqB, testPCb, mulB, ypc, rfl⟩ := two.observed
  have eqSQ := sqA.public sqB same pc
  have test : observations bitCode a = observations bitCode b := test_public (by rw [apc, bpc, same.pc])
  have branch : (exponent start).getLsbD i.val = (exponent other).getLsbD i.val := by rw [same.exponentValue]
  have pcTested : (execute bitCode a).pc = (execute bitCode b).pc := by rw [testPCa, testPCb, branch, same.pc]
  have product : pe = pf := by
    cases hit : (exponent start).getLsbD i.val
    · have miss : (exponent other).getLsbD i.val = false := branch.symm.trans hit
      simp only [optionalProduct, hit, Bool.false_eq_true, if_false] at mulA
      simp only [optionalProduct, miss, Bool.false_eq_true, if_false] at mulB
      exact mulA.trans mulB.symm
    · have present : (exponent other).getLsbD i.val = true := branch.symm.trans hit
      simp only [optionalProduct, hit, if_true] at mulA
      simp only [optionalProduct, present, if_true] at mulB
      exact mulA.public mulB same pcTested
  rw [eqSQ, test, product, latch_public false (show x.pc = y.pc by rw [xpc, ypc, same.pc])]

theorem paired_low_bits {baseA baseB : Addr} (a : Invocation baseA) (b : Invocation baseB)
    (same : SamePublic a.cpu b.cpu) (s t : CPU) (i : Nat) (fits : i < 64)
    (headA : LoopHead a.cpu s i) (headB : LoopHead b.cpu t i) :
    ∃ x y events, Path a.cpu s events x ∧ Path b.cpu t events y ∧
      LoopDone a.cpu x ∧ LoopDone b.cpu y ∧ events.length ≤ (i + 1) * roundBound := by
  induction i generalizing s t with
  | zero =>
    obtain ⟨x, e, runA, endA, _, traceA⟩ := low_round a s ⟨0, fits⟩ headA
    obtain ⟨y, f, runB, endB, _, traceB⟩ := low_round b t ⟨0, fits⟩ headB
    have pc : s.pc = t.pc := by rw [headA.pc, headB.pc, same.pc]
    have h := traceA.public traceB same pc
    exact ⟨x, y, e, runA, h.symm ▸ runB, endA rfl, endB rfl, by simpa using traceA.length⟩
  | succ i ih =>
    obtain ⟨x, e, runA, _, nextA, traceA⟩ := low_round a s ⟨i + 1, fits⟩ headA
    obtain ⟨y, f, runB, _, nextB, traceB⟩ := low_round b t ⟨i + 1, fits⟩ headB
    have pc : s.pc = t.pc := by rw [headA.pc, headB.pc, same.pc]
    have h := traceA.public traceB same pc
    obtain ⟨outA, outB, body, tailA, tailB, endA, endB, len⟩ := ih x y (by omega) (nextA i rfl) (nextB i rfl)
    refine ⟨outA, outB, e ++ body, runA.append tailA, (h.symm ▸ runB).append tailB, endA, endB, ?_⟩
    rw [List.length_append, Nat.add_mul, Nat.one_mul]
    have counted := traceA.length
    omega

end Crypto.BlsFp12CyclotomicPow.RISCV64
