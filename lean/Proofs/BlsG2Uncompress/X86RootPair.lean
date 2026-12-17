import Proofs.BlsG2Uncompress.X86Radicand
import Proofs.BlsFp2Sqrt.X86_64Equal

set_option maxRecDepth 25000
set_option maxHeartbeats 900000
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

open Crypto.BlsFp2Sqrt.X86_64
open Crypto.BlsFpMul.X86_64 (Readable)
open Crypto.BlsFpNeg (modulus)
open Crypto.Keccak256 (byteLength)

variable [build : SqrtBuild]

def rootInput (s : Cpu) := (readFp2 (byteView s.mem) (s.regs.get .rdi)).bytes

omit build in
theorem root_input_eq (s : Cpu) : inputValue s = rootInput s := by
  simp only [rootInput, inputValue, readFp2, inputArea, native_limbs]
  rfl

structure RootCall (base : Val) (ra : Authority) (s : Cpu) (ev : List Event) (t : Cpu) : Prop where
  path : LinkedReplay (Crypto.BlsFp2Sqrt.X86_64.family base) ra s ev t
  frame : CallFrame s t
  status : t.regs.get .rax = if (BlsFp2Sqrt.reference (rootInput s)).isSome then 0#64 else 10#64
  value : ∀ y, BlsFp2Sqrt.reference (rootInput s) = some y →
    (readFp2 (byteView t.mem) (s.regs.get .rsi)).bytes = packed y
  outside : ∀ p, ¬(Crypto.BlsFp2Sqrt.X86_64.scope base s).exclusive p → t.mem.read p = s.mem.read p

private theorem root_call (c : Resources base)
    (path : LinkedReplay (Crypto.BlsFp2Sqrt.X86_64.family base) (clipped c).authority (clipped c).cpu ev t)
    (res : CallResult (clipped c) t) : RootCall base c.authority c.cpu ev t := by
  refine ⟨widen_serial (clipped_subset c) path, ⟨res.pc, res.stack, res.live, res.saved⟩, ?_, ?_,
    fun p away => path.keeps_unwritable p (fun hit => away hit.2)⟩
  · rw [← root_input_eq]
    exact res.status
  · intro y ok
    rw [← root_input_eq] at ok
    exact bytes_of_values (res.value y ok)

theorem root_pair (c d : Resources base) (same : SamePublic (clipped c) (clipped d)) :
    ∃ e u v, e.length ≤ Crypto.BlsFp2Sqrt.X86_64.instructionBound ∧
      RootCall base c.authority c.cpu e u ∧ RootCall base d.authority d.cpu e v := by
  obtain ⟨u, v, e, le, p, q, r, w⟩ := whole_pair same
  exact ⟨e, u, v, le, root_call c p r, root_call d q w⟩

theorem RootCall.writes (call : RootCall (CallSite.sqrt.target fast base) ra t ev u)
    (h : AtChild fast base .sqrt a s t) : WritesField a t u 1264 96 := by
  constructor
  intro p stk out
  apply call.outside
  change ¬((Region.mk (t.regs.get .rsp - 1264#64) 1264).Contains p ∨
    (Region.mk (t.regs.get .rsi) 96).Contains p)
  simp only [h.step.stack, h.step.second, CallSite.second, h.before.stack, BitVec.sub_sub]
  exact fun hit => hit.elim stk out

#print axioms root_input_eq
#print axioms root_pair
#print axioms RootCall.writes

end Crypto.BlsG2Uncompress.X86_64
