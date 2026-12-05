import Proofs.BlsFp12CyclotomicPow.X86ObservationPublic
import Proofs.BlsFp12CyclotomicPow.X86Rounds
import Proofs.BlsFp12CyclotomicSquare.X86Equal
import Proofs.BlsFp12Mul.X86Equal

set_option autoImplicit false
set_option maxRecDepth 15000

namespace Crypto.BlsFp12CyclotomicPow.X86_64

open X86
open Crypto.X86_64 (Event)
open Crypto.AES128CTR.X86_64 (PublicRegisters)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_live_before)
open Crypto.BlsFp2Add.X86_64 (lea_reg)
open Crypto.BlsFp12Mul (values fromFp12)
open Crypto.BlsFp12CyclotomicSquare (InSubgroup)

private theorem args_public (k : Child) {u v : Cpu} (pc : u.rip = v.rip)
    (liveU : u.ms = none) (liveV : v.ms = none) :
    observations k.arguments u = observations k.arguments v := by
  cases k <;> simp (config := {decide := true}) [Child.arguments, multiplyArgs, squareArgs, observations,
    step, Cpu.stopped, Cpu.setReg, Cpu.setRip, Ea.addr, Ea.offset, observed, Crypto.X86_64.dataAccesses, liveU, liveV, pc, BitVec.add_assoc]

theorem CallTrace.public {start other s t x y : Cpu} {kind : Child} {e f : List Event}
    (one : CallTrace start s x kind e) (two : CallTrace other t y kind f)
    (same : SamePublic start other) (pc : s.rip = t.rip) (left : s.ms = none) (right : t.ms = none) : e = f := by
  obtain ⟨a, p, ep, rfl, launchA, rhsA, traceA, rfl⟩ := one.observed
  obtain ⟨b, q, eq, rfl, launchB, rhsB, traceB, rfl⟩ := two.observed
  have apc : (execute kind.arguments s).rip = (execute kind.arguments t).rip := by
    cases kind
    · change (execute squareArgs s).rip = (execute squareArgs t).rip
      rw [(square_effect s left).pc, (square_effect t right).pc, pc]
    · change (execute multiplyArgs s).rip = (execute multiplyArgs t).rip
      rw [(multiply_effect s left).pc, (multiply_effect t right).pc, pc]
  have addr : (callLink start).base = (callLink other).base := by rw [call_link_addr, call_link_addr, same.stack]
  have childPC : p.rip = q.rip := by
    rw [launchA.loc, launchB.loc]
    cases kind <;> simp [Child.image, Image.address, squareAnchor, multiplyAnchor, same.pc,
      BlsFp12CyclotomicSquare.X86_64.Image.addr, BlsFp12Mul.X86_64.Image.addr,
      BlsFp12CyclotomicSquare.X86_64.anchor, BlsFp12Mul.X86_64.anchor]
  have childSP : p.regs.get .rsp = q.regs.get .rsp := by rw [launchA.facts.sp, launchB.facts.sp, addr]
  have dst : p.regs.get .rdi = q.regs.get .rdi := by rw [launchA.facts.result, launchB.facts.result, same.result]
  have src : p.regs.get .rsi = q.regs.get .rsi := by rw [launchA.facts.left, launchB.facts.left, same.result]
  have ret : p.mem.readSize .q (p.regs.get .rsp) = q.mem.readSize .q (q.regs.get .rsp) := by
    rw [launchA.facts.sp, launchB.facts.sp, launchA.continuation, launchB.continuation, same.pc]
  have trace : ep = eq := by
    cases kind
    · exact SquareTrace.public traceA traceB ⟨childPC, childSP, dst, src, ret⟩
    · have rhs : p.regs.get .rdx = q.regs.get .rdx := by
        rw [launchA.right, launchB.right, rhsA rfl, rhsB rfl, same.operand]
      exact MultiplyTrace.public traceA traceB ⟨childPC, childSP, dst, src, rhs, ret⟩
  rw [args_public kind pc left right, apc, addr, trace]

theorem test_args_public {s t : Cpu} (pc : s.rip = t.rip) (left : s.ms = none) (right : t.ms = none)
    (a b : Fin 64) (as' : s.regs.get .r13 = BitVec.ofNat 64 a.val)
    (bs' : t.regs.get .r13 = BitVec.ofNat 64 b.val) :
    observations testArgs s = observations testArgs t := by
  apply scalar_public testArgs []
  · intro i mem
    simp only [testArgs, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact ⟨.mov .q (.reg .rax) (.reg .r12), rfl⟩
    · exact ⟨.mov .d (.reg .rcx) (.reg .r13), rfl⟩
  · decide +kernel
  · exact ⟨pc, by simp⟩
  · rw [test_args s a left as']; exact left
  · rw [test_args t b right bs']; exact right

theorem RoundTrace.public {start other s t : Cpu} {i : Fin 64} {e f : List Event}
    (one : RoundTrace start s i e) (two : RoundTrace other t i f)
    (same : SamePublic start other) (pc : s.rip = t.rip) (left : s.ms = none) (right : t.ms = none) : e = f := by
  obtain ⟨a, _, se, pe, apc, alive, ai, sqA, testA, testPCa, mulA, rfl⟩ := one.observed
  obtain ⟨b, _, sf, pf, bpc, blive, bi, sqB, testB, testPCb, mulB, rfl⟩ := two.observed
  have eqSQ := sqA.public sqB same pc left right
  have bodyPC : a.rip = b.rip := by rw [apc, bpc, same.pc]
  have test := test_args_public bodyPC alive blive i i ai bi
  have branch : (exponent start).getLsbD i.val = (exponent other).getLsbD i.val := by rw [same.exponentValue]
  have pcTested : (execute bitTest a).rip = (execute bitTest b).rip := by rw [testPCa, testPCb, branch, same.pc]
  have product : pe = pf := by
    cases hit : (exponent start).getLsbD i.val
    · have miss : (exponent other).getLsbD i.val = false := branch.symm.trans hit
      have ea : pe = [] := (show pe = [] ∧ _ from by simpa only [optionalProduct, hit, Bool.false_eq_true, if_false] using mulA).1
      have eb : pf = [] := (show pf = [] ∧ _ from by simpa only [optionalProduct, miss, Bool.false_eq_true, if_false] using mulB).1
      exact ea.trans eb.symm
    · have present : (exponent other).getLsbD i.val = true := branch.symm.trans hit
      simp only [optionalProduct, hit, if_true] at mulA
      simp only [optionalProduct, present, if_true] at mulB
      exact mulA.public mulB same pcTested testA testB
  rw [eqSQ, test, product, same.pc]

def childCount : Child → Nat
  | .square => BlsFp12CyclotomicSquare.X86_64.traceCount
  | .multiply => BlsFp12Mul.X86_64.traceCount

theorem CallTrace.length {start before out : Cpu} {kind : Child} {events : List Event}
    (h : CallTrace start before out kind events) :
    events.length = kind.arguments.length + (1 + childCount kind) := by
  obtain ⟨_, _, _, _, _, _, trace, rfl⟩ := h.observed
  simp only [List.length_append, List.length_singleton, observations_length]
  congr 2
  cases kind
  · obtain ⟨_, _, _, child⟩ := (show SquareTrace _ _ _ from trace).trace
    exact BlsFp12CyclotomicSquare.X86_64.call_length child
  · obtain ⟨_, _, _, child⟩ := (show MultiplyTrace _ _ _ from trace).trace
    exact BlsFp12Mul.X86_64.call_length child

def roundBound : Nat := squareArgs.length + multiplyArgs.length + testArgs.length + 7 +
  childCount .square + childCount .multiply

theorem RoundTrace.length {start s : Cpu} {i : Fin 64} {events : List Event}
    (h : RoundTrace start s i events) : events.length ≤ roundBound := by
  obtain ⟨_, _, se, pe, _, _, _, sq, _, _, mul, rfl⟩ := h.observed
  have bound : pe.length ≤ multiplyArgs.length + (1 + childCount .multiply) := by
    cases bit : (exponent start).getLsbD i.val
    · simp only [optionalProduct, bit, Bool.false_eq_true, if_false] at mul
      rw [mul.1]
      exact Nat.zero_le _
    · simp only [optionalProduct, bit, if_true] at mul
      exact mul.length.le
  have squareLen := sq.length
  change se.length = squareArgs.length + (1 + childCount .square) at squareLen
  simp only [List.length_append, List.length_cons, List.length_nil, observations_length, squareLen, roundBound]
  omega

theorem paired_low_bits {baseA baseB : Val} (a : Invocation baseA) (b : Invocation baseB)
    (same : SamePublic a.cpu b.cpu) (s t : Cpu) (i : Nat) (fits : i < 64)
    (headA : LoopHead a.cpu s i) (headB : LoopHead b.cpu t i) :
    ∃ x y events, Path a.cpu a.authority s events x ∧ Path b.cpu b.authority t events y ∧
      LoopDone a.cpu x ∧ LoopDone b.cpu y ∧ events.length ≤ (i + 1) * roundBound := by
  induction i generalizing s t with
  | zero =>
    obtain ⟨x, e, runA, endA, _, traceA⟩ := low_round a s ⟨0, fits⟩ headA
    obtain ⟨y, f, runB, endB, _, traceB⟩ := low_round b t ⟨0, fits⟩ headB
    have pc : s.rip = t.rip := by rw [headA.pc, headB.pc, same.pc]
    have h := traceA.public traceB same pc headA.state.live headB.state.live
    exact ⟨x, y, e, runA, h.symm ▸ runB, endA rfl, endB rfl, by simpa using traceA.length⟩
  | succ i ih =>
    obtain ⟨x, e, runA, _, nextA, traceA⟩ := low_round a s ⟨i + 1, fits⟩ headA
    obtain ⟨y, f, runB, _, nextB, traceB⟩ := low_round b t ⟨i + 1, fits⟩ headB
    have pc : s.rip = t.rip := by rw [headA.pc, headB.pc, same.pc]
    have h := traceA.public traceB same pc headA.state.live headB.state.live
    obtain ⟨outA, outB, body, tailA, tailB, endA, endB, len⟩ := ih x y (by omega) (nextA i rfl) (nextB i rfl)
    refine ⟨outA, outB, e ++ body, runA.append tailA, (h.symm ▸ runB).append tailB, endA, endB, ?_⟩
    rw [List.length_append, Nat.add_mul, Nat.one_mul]
    have counted := traceA.length
    omega

end Crypto.BlsFp12CyclotomicPow.X86_64
