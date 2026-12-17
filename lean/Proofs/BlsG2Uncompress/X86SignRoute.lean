import Proofs.BlsG2Uncompress.X86SignEvents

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
open Crypto.BlsG1Uncompress.X86_64 (parserAuthority parser_authority_scoped)

variable {high : Bool} {u v : Cpu} {ev : List Event}


open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp2Add (Element)
variable {site : CallSite} {off : Nat} {x : Element} {m n : Cpu}

open Crypto.BlsFpNeg (modulus)
open Crypto.Keccak256 (byteLength)
variable {args trail : List Event} {y : Nat × Nat}

open Crypto.X86_64 (DataByte)
open Crypto.BlsFp12Conjugate (copiedRegion copyWords slice_valid slice_inside slices_disjoint)
open Crypto.BlsG2Double (pointRegion readPoint)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)
open Crypto.BlsG1Uncompress.X86_64 (DataGrants)
open EthLib.Base.ByteOrder (toLE)
variable {z : Element}

open Crypto.BlsG1Neg (copyRegion)
open Crypto.BlsG1Uncompress.X86_64 (copy_region_grants wrapper_replay_image)
open Crypto.BlsFp6Mul.X86_64 (Subset permits_weaken)
variable {wa wb : Authority}

open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.BlsG1Neg.X86_64 (observations observations_append replay_observes)

def signNext (a : Cpu) (z : Element) :=
  if signValue z = signWord (inputBytes a)[0] then 0x5ac else CallSite.negate.start

structure Decision (fast : Bool) (base : Val) (wa : Authority) (a : Cpu) (ev : List Event)
    (t : Cpu) (x z : Element) : Prop where
  path : LinkedReplay (signedFamily fast base) wa a ev t
  next : Reached fast base (signNext a z) wa a t
  point : readPoint (byteView t.mem) (a.regs.get .rbp) = ⟨x, z, one⟩
  second : coord a t 96 = z

theorem Published.route (p : Published fast base wa a ev s x z)
    (code : CodeAuthority (instructions fast) base wa) (target : X86.canonical (base + 0x5ac#64) = true)
    (read : ReadSign wa a) (head : a.regs.get .r12 = (headerByte a).zeroExtend 64) :
    Decision fast base wa a (ev ++ signEvents (base + 0x58a#64) (a.regs.get .rsp)) (execute signTest s) x z := by
  have h := p.next.cursor
  have first := prepare_sign s h.live
  have address : X86.canonical ((execute signPrepare s).rip + 24#64) = true := by
    rw [first.pc, h.pc, BitVec.add_assoc, BitVec.add_assoc]; exact target
  have branch := route_sign _ first.live address
  have final : execute signTest s = execute [signCompare, signBranch] (execute signPrepare s) := by
    rw [signTest, execute_append]
  have live : (execute signTest s).ms = none := by rw [final]; exact branch.live
  have grant : ReadSign wa s := by unfold ReadSign; rw [h.stack]; exact read
  obtain ⟨e, proof⟩ := wrapper_replay_image (sign_checked fast) h.pc p.next.image code
    (sign_grants s h.live grant) live
  have matched : e = signEvents (base + 0x58a#64) (a.regs.get .rsp) := by
    rw [replay_observes proof]
    change observations signTest s = _
    rw [sign_events s h.live, h.pc, h.stack]
  have path : LinkedReplay (profileWrapperFamily fast base) wa s
      (signEvents (base + 0x58a#64) (a.regs.get .rsp)) (execute signTest s) := by
    rw [← matched]
    exact profile_wrapper_linked proof
  have memory : (execute signTest s).mem = s.mem := by rw [final, branch.memory, first.memory]
  have regs : (execute signTest s).regs = (execute signPrepare s).regs := by rw [final, branch.registers]
  refine ⟨p.path.append ((wrapper_root path).sumLeft _),
    ⟨⟨?_, live, ?_, ?_, ?_, ?_⟩, p.next.kept.trans (preserved path),
      path.keeps_code ⟨code.code, code.separate⟩ p.next.image⟩, ?_, ?_⟩
  · rw [final, branch.pc, first.pc, first.bit, first.memory, first.stack, h.header, h.stack,
      requested_bit a head, p.sign, h.pc, signNext]
    by_cases same : signValue z = signWord (inputBytes a)[0]
    · rw [if_pos same.symm, if_pos same, BitVec.add_assoc, BitVec.add_assoc]; rfl
    · rw [if_neg (Ne.symm same), if_neg same, BitVec.add_assoc, BitVec.add_assoc]; rfl
  · rw [regs, first.stack, h.stack]
  · rw [regs, sign_test_input s h.live, h.input]
  · rw [regs, first.output, h.output]
  · rw [regs, first.header, h.header]
  · rw [memory]; exact p.point
  · rw [coord, memory]; exact p.second

theorem decision_paired (pair : HeaderPair fast base ra rb a b)
    (p : Published fast base wa a ev s x z) (q : Published fast base wb b ev t x z)
    (l : CopyRoom fast base ra wa a) (r : CopyRoom fast base rb wb b)
    (target : X86.canonical (base + 0x5ac#64) = true) (first : ReadSign wa a) (second : ReadSign wb b) :
    ∃ e u v, e.length = ev.length + 5 ∧ Decision fast base wa a e u x z ∧ Decision fast base wb b e v x z := by
  have left := p.route l.code target first pair.headA
  have right := q.route r.code target second pair.headB
  rw [← pair.cursor.stack] at right
  exact ⟨_, _, _, by rw [List.length_append]; rfl, left, right⟩

#print axioms Published.route
#print axioms decision_paired

end Crypto.BlsG2Uncompress.X86_64
