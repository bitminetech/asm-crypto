import Proofs.BlsG2Uncompress.X86PowerPair
import Proofs.BlsFp2AddStandard.X86Equal

set_option maxRecDepth 25000
set_option maxHeartbeats 1050000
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
open Crypto.BlsFp2Add (Element)
variable {site : CallSite} {off : Nat} {x : Element} {m n : Cpu}

open Crypto.BlsFp2AddStandard.X86_64
open Crypto.BlsFpNeg.X86_64 (memoryWords)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFp2Add (Coefficients)

theorem fp2_read (s : Cpu) (r : Region) :
    readFp2 (byteView s.mem) r.base =
      ⟨memoryWords s (lane r false).base, memoryWords s (lane r true).base⟩ := by
  simp only [readFp2, ← native_limbs, lane, Crypto.HMACSHA256.regionSlice, offset, Bool.false_eq_true,
    if_false, if_true, BitVec.add_zero]
  rfl

theorem fp2_lanes {r : Region} (value : (readFp2 (byteView s.mem) r.base).bytes = x)
    (valid : BlsG2Neg.ValidCoordinate x) : ∀ hi, (memoryWords s (lane r hi).base).value < modulus := by
  have ok := coeffs_valid value valid
  rw [fp2_read] at ok
  intro hi
  cases hi
  · exact ok.1
  · exact ok.2

theorem fp2_result (s : Cpu) (r : Region) :
    resultWords s r = (readFp2 (byteView s.mem) r.base).bytes := by rw [fp2_read]; rfl

structure AddCall (fast : Bool) (base : Val) (ra : Authority) (s : Cpu) (ev : List Event) (t : Cpu) : Prop where
  path : LinkedReplay (Crypto.BlsFp2AddStandard.X86_64.family fast base) ra s ev t
  value : (readFp2 (byteView t.mem) (s.regs.get .rdx)).bytes =
    packed (BlsFp2AddStandard.ethlibReference (readFp2 (byteView s.mem) (s.regs.get .rdi)).bytes
      (readFp2 (byteView s.mem) (s.regs.get .rsi)).bytes)
  frame : CallFrame s t
  outside : ∀ p, ¬(Crypto.BlsFp2AddStandard.X86_64.scope fast base s).exclusive p → t.mem.read p = s.mem.read p

attribute [local irreducible] native

private theorem add_call {c : Call fast base} {head lo mid hi tail : List Event} (run : Run c head lo mid hi tail) :
    AddCall fast base c.authority c.cpu (events c head lo mid hi tail) (native fast base c.cpu) := by
  have path := run.before_tail.append run.tail
  have widened := parser_outer (outer := c.authority)
    (scope := Crypto.BlsFp2AddStandard.X86_64.scope fast base c.cpu)
    (code := fun p => (wrapperRegion base).Contains p ∨ (scalarRegion fast base).Contains p) path
  have res := run.verified_result (native fast base c.cpu).mem (fun _ _ => rfl)
  refine ⟨widened, ?_, ⟨res.returns, res.stack, res.live, res.saved⟩,
    fun p away => path.keeps_unwritable p (fun hit => away hit.2)⟩
  have value := run.coefficients
  rw [fp2_result, fp2_result] at value
  change (readFp2 (byteView (native fast base c.cpu).mem) (dst c.cpu).base).bytes = _
  rw [fp2_read]
  exact bytes_of_values value

theorem add_pair (c d : Call fast base) (same : SamePublic c.cpu d.cpu) :
    ∃ e u v, e.length = Crypto.BlsFp2AddStandard.X86_64.stepCount ∧
      AddCall fast base c.authority c.cpu e u ∧ AddCall fast base d.authority d.cpu e v := by
  obtain ⟨_, _, _, _, _, p⟩ := build_run c
  obtain ⟨_, _, _, _, _, q⟩ := build_run d
  refine ⟨_, _, native fast base d.cpu, p.event_count, add_call p, ?_⟩
  unfold events
  rw [paired p q same]
  exact add_call q

theorem AddCall.writes (call : AddCall fast (CallSite.add.target fast base) ra t ev u)
    (h : AtChild fast base .add a s t) : WritesField a t u 32 192 := by
  constructor
  intro p stk out
  apply call.outside
  change ¬((Region.mk (t.regs.get .rsp - 32#64) 32).Contains p ∨
    (Region.mk (t.regs.get .rdx) 96).Contains p)
  simp only [h.step.stack, h.step.third, CallSite.third, h.before.stack, BitVec.sub_sub]
  exact fun hit => hit.elim stk out

#print axioms fp2_read
#print axioms fp2_lanes
#print axioms fp2_result
#print axioms add_pair
#print axioms AddCall.writes

end Crypto.BlsG2Uncompress.X86_64
