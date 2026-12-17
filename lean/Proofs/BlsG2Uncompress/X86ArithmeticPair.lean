import Proofs.BlsG2Uncompress.X86FiniteParse
import Proofs.BlsFp2SquareStandard.X86Equal
import Proofs.BlsFp2MulStandard.X86Equal

set_option maxRecDepth 25000
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsG2Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.BlsFpNeg.ARM64 (readWords)

variable {fast : Bool} {base : Val} {ra rb : Authority} {a b s t : Cpu}


open Crypto.X86_64 (Event savedReg)
open Crypto.X86_64.Linked (Family)
open Crypto.BlsG1Uncompress.X86_64 (StandardParserEntry ADXParserEntry)
open Crypto.BlsFpNeg (FieldElement modulusWords)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFpCanonical.X86_64 (stack wideStack)

variable {high : Bool} {u v : Cpu} {ev : List Event}


open Crypto.BlsFp6Neg (readFp2)

structure CallFrame (s t : Cpu) : Prop where
  pc : t.rip = s.mem.readSize .q (s.regs.get .rsp)
  stack : t.regs.get .rsp = s.regs.get .rsp + 8#64
  live : t.ms = none
  saved : ∀ i : Fin 6, t.regs.get (savedReg i) = s.regs.get (savedReg i)

section
open Crypto.BlsFp2SquareStandard.X86_64

structure SquareCall (fast : Bool) (base : Val) (ra : Authority) (s : Cpu) (ev : List Event) (t : Cpu) : Prop where
  path : LinkedReplay (Crypto.BlsFp2SquareStandard.X86_64.family fast base) ra s ev t
  value : (readFp2 (byteView t.mem) (s.regs.get .rsi)).bytes =
    packed (BlsFp2SquareStandard.ethlibReference (readFp2 (byteView s.mem) (s.regs.get .rdi)).bytes)
  frame : CallFrame s t
  outside : ∀ p, ¬(Crypto.BlsFp2SquareStandard.X86_64.parameters fast s).exclusive p → t.mem.read p = s.mem.read p

private theorem square_call (c : Resources fast base)
    (p : Path fast (clipped c).cpu (clipped c).authority (clipped c).cpu ev t)
    (res : NativeResult (clipped c).toResources t) :
    SquareCall fast base c.authority c.cpu ev t := by
  have path : LinkedReplay (Crypto.BlsFp2SquareStandard.X86_64.family fast c.cpu.rip) c.authority c.cpu ev t :=
    widen_serial (clipped_subset c) p
  rw [c.pc] at path
  refine ⟨path, bytes_of_values res.value, ⟨res.returns, res.stack, res.live, res.saved⟩, ?_⟩
  exact fun addr away => p.keeps_unwritable addr (fun h => away h.2)

theorem square_pair (c d : Resources fast base) (same : SamePublic c.cpu d.cpu) :
    ∃ e x y, e.length = Crypto.BlsFp2SquareStandard.X86_64.traceCount fast ∧
      SquareCall fast base c.authority c.cpu e x ∧ SquareCall fast base d.authority d.cpu e y := by
  obtain ⟨e, p, res, obs⟩ := full_execution (clipped c)
  obtain ⟨f, q, out, obs'⟩ := full_execution (clipped d)
  have equal := public_trace (clipped c) (clipped d) same obs obs'
  subst f
  exact ⟨_, _, _, call_length obs, square_call c p res, square_call d q out⟩

end

section
open Crypto.BlsFp2MulStandard.X86_64

structure MulCall (fast : Bool) (base : Val) (ra : Authority) (s : Cpu) (ev : List Event) (t : Cpu) : Prop where
  path : LinkedReplay (Crypto.BlsFp2MulStandard.X86_64.family fast base) ra s ev t
  value : (readFp2 (byteView t.mem) (s.regs.get .rdx)).bytes =
    packed (BlsFp2MulStandard.ethlibReference (readFp2 (byteView s.mem) (s.regs.get .rdi)).bytes
      (readFp2 (byteView s.mem) (s.regs.get .rsi)).bytes)
  frame : CallFrame s t
  outside : ∀ p, ¬(Crypto.BlsFp2MulStandard.X86_64.parameters fast s).exclusive p → t.mem.read p = s.mem.read p

private theorem mul_call (c : Resources fast base)
    (p : Path fast (clipped c).cpu (clipped c).authority (clipped c).cpu ev t)
    (res : NativeResult (clipped c).toResources t) :
    MulCall fast base c.authority c.cpu ev t := by
  have path : LinkedReplay (Crypto.BlsFp2MulStandard.X86_64.family fast c.cpu.rip) c.authority c.cpu ev t :=
    widen_serial (clipped_subset c) p
  rw [c.pc] at path
  refine ⟨path, bytes_of_values res.value, ⟨res.returns, res.stack, res.live, res.saved⟩, ?_⟩
  exact fun addr away => p.keeps_unwritable addr (fun h => away h.2)

theorem mul_pair (c d : Resources fast base) (same : SamePublic c.cpu d.cpu) :
    ∃ e x y, e.length = Crypto.BlsFp2MulStandard.X86_64.traceCount fast ∧
      MulCall fast base c.authority c.cpu e x ∧ MulCall fast base d.authority d.cpu e y := by
  obtain ⟨e, p, res, obs⟩ := full_execution (clipped c)
  obtain ⟨f, q, out, obs'⟩ := full_execution (clipped d)
  have equal := public_trace (clipped c) (clipped d) same obs obs'
  subst f
  exact ⟨_, _, _, call_length obs, mul_call c p res, mul_call d q out⟩

end

#print axioms square_pair
#print axioms mul_pair

end Crypto.BlsG2Uncompress.X86_64
