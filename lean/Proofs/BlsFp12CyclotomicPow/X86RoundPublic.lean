import Proofs.BlsFp12CyclotomicPow.X86ObservationPublic
import Proofs.BlsFp12CyclotomicPow.X86RoundCall
import Proofs.BlsFp12CyclotomicSquareStandard.X86Equal
import Proofs.BlsFp12MulStandard.X86Equal

set_option autoImplicit false
set_option maxRecDepth 15000

namespace Crypto.BlsFp12CyclotomicPow.X86_64

variable [FeatureProfile]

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


private theorem square_pair {x y : Val} (c : BlsFp12CyclotomicSquareStandard.X86_64.Invocation x) (d : BlsFp12CyclotomicSquareStandard.X86_64.Invocation y)
    (eq : x = y) (same : BlsFp12CyclotomicSquareStandard.X86_64.Public c.cpu d.cpu) :
    ∃ outL outR trace, trace.length ≤ BlsFp12CyclotomicSquareStandard.X86_64.instructionBound ∧
      BlsFp12CyclotomicSquareStandard.X86_64.Path c.cpu c.authority c.cpu trace outL ∧
      BlsFp12CyclotomicSquareStandard.X86_64.Path d.cpu d.authority d.cpu trace outR ∧
      BlsFp12CyclotomicSquareStandard.X86_64.SerialResult c outL ∧ BlsFp12CyclotomicSquareStandard.X86_64.SerialResult d outR := by
  subst y
  exact BlsFp12CyclotomicSquareStandard.X86_64.paired c d same

private theorem multiply_pair {x y : Val} (c : BlsFp12MulStandard.X86_64.Invocation x) (d : BlsFp12MulStandard.X86_64.Invocation y)
    (eq : x = y) (same : BlsFp12MulStandard.X86_64.Public c.cpu d.cpu) :
    ∃ outL outR trace, trace.length ≤ BlsFp12MulStandard.X86_64.instructionBound ∧
      BlsFp12MulStandard.X86_64.Path c.cpu c.authority c.cpu trace outL ∧
      BlsFp12MulStandard.X86_64.Path d.cpu d.authority d.cpu trace outR ∧
      BlsFp12MulStandard.X86_64.SerialResult c outL ∧ BlsFp12MulStandard.X86_64.SerialResult d outR := by
  subst y
  exact BlsFp12MulStandard.X86_64.paired c d same

theorem call_pair {x y : Val} (c : Invocation x) (d : Invocation y) (same : SamePublic c.cpu d.cpu)
    {s t : Cpu} {k : Child} {i : Fin 64} {a b : EthLib.Cryptography.Bls.Fp12}
    (left : BeforeCall c.cpu s k i a) (right : BeforeCall d.cpu t k i b) :
    ∃ u v events, events.length ≤ 4 + k.limit ∧ Path c.cpu c.authority s events u ∧
      Path d.cpu d.authority t events v ∧ CallResult c.cpu s u k i (k.apply a (baseValue c.cpu)) ∧
      CallResult d.cpu t v k i (k.apply b (baseValue d.cpu)) := by
  obtain ⟨l,lp,lh⟩ := prepare c left
  obtain ⟨r,rp,rh⟩ := prepare d right
  have pc : s.rip = t.rip := by rw [left.pc,right.pc,same.pc]
  have head : callTrace c.cpu s k = callTrace d.cpu t k := by
    unfold callTrace
    rw [args_public k pc left.state.live right.state.live, same.pc,call_link_addr,call_link_addr,same.stack]
  rw [← head] at rp
  have front : (callTrace c.cpu s k).length ≤ 4 := by
    simp only [callTrace,List.length_append, observations_length,List.length_cons,List.length_nil]
    cases k <;> decide
  have sp : l.regs.get .rsp = r.regs.get .rsp := by
    rw [lh.facts.sp,rh.facts.sp,call_link_addr,call_link_addr,same.stack]
  have ret : l.mem.readSize .q (l.regs.get .rsp) = r.mem.readSize .q (r.regs.get .rsp) := by
    rw [lh.facts.sp,rh.facts.sp,lh.continuation,rh.continuation,same.pc]
  have temp : (scratch c.cpu).base = (scratch d.cpu).base := by rw [scratch_addr,scratch_addr,same.stack]
  cases k with
  | square =>
    obtain ⟨u,v,e,bound,ln,rn,la,ra⟩ := square_pair (squareCall c lh) (squareCall d rh)
      (anchor_public same .square) ⟨(lh.operand.trans (same.result.trans rh.operand.symm)), (lh.arg.trans (temp.trans rh.arg.symm)),sp,ret⟩
    obtain ⟨lrun,lpost⟩ := squarePost (s := s) c lh ln la
    obtain ⟨rrun,rpost⟩ := squarePost (s := t) d rh rn ra
    refine ⟨_,_,_,?_,lp.append lrun,rp.append rrun,lpost,rpost⟩
    rw [List.length_append]
    exact Nat.add_le_add front bound
  | multiply =>
    obtain ⟨u,v,e,bound,ln,rn,la,ra⟩ := multiply_pair (multiplyCall c lh) (multiplyCall d rh)
      (anchor_public same .multiply) ⟨lh.operand.trans (temp.trans rh.operand.symm), lh.arg.trans (same.operand.trans rh.arg.symm), (lh.dst rfl).trans (same.result.trans (rh.dst rfl).symm),sp,ret⟩
    obtain ⟨lrun,lpost⟩ := multiplyPost (s := s) c lh ln la
    obtain ⟨rrun,rpost⟩ := multiplyPost (s := t) d rh rn ra
    refine ⟨_,_,_,?_,lp.append lrun,rp.append rrun,lpost,rpost⟩
    rw [List.length_append]
    exact Nat.add_le_add front bound

end Crypto.BlsFp12CyclotomicPow.X86_64
