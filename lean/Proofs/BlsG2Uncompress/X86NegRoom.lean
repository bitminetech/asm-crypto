import Proofs.BlsG2Uncompress.X86NegFamily
import Proofs.BlsG2Uncompress.X86SignRoute

set_option maxRecDepth 25000
set_option maxHeartbeats 850000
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

open Crypto.BlsFp2NegStandard.X86_64
open Crypto.BlsG1Uncompress.X86_64 (wrapperFamily)
open Crypto.X86_64.Linked (sumFamily)
open Crypto.X86_64.FieldReplay (Replay)
open Crypto.BlsFpNeg.X86_64 (memoryWords)
open Crypto.BlsFp2Add (Coefficients)

structure NegRoom (wa : Authority) (s : Cpu) : Prop where
  target : X86.canonical (calleeAddr s.rip) = true
  lowerReturn : X86.canonical (resume s.rip false) = true
  upperReturn : X86.canonical (resume s.rip true) = true
  dstValid : (destination s).Valid
  leftValid : (left s).Valid
  poolValid : (modulusTable s).Valid
  scratchValid : (scratch s).Valid
  returnValid : (outerLink s).Valid
  scratchLeft : (scratch s).Disjoint (left s)
  scratchResult : (scratch s).Disjoint (destination s)
  scratchPool : (scratch s).Disjoint (modulusTable s)
  scratchReturn : (scratch s).Disjoint (outerLink s)
  resultPool : (destination s).Disjoint (modulusTable s)
  resultReturn : (destination s).Disjoint (outerLink s)
  leftDisjoint : (destination s).Disjoint (left s)
  pool : memoryWords s (modulusTable s).base = modulusWords
  poolFixed : Frozen wa (modulusTable s)
  placed : Placed s s wa
  valid : ∀ i, (imageRegion s i).Valid
  frozen : ∀ i, Frozen wa (imageRegion s i)
  grants : Grants s wa
  stackAligned : (s.regs.get .rsp).toNat % 16 = 8
  resultAligned : (destination s).base.toNat % 8 = 0
  leftAligned : (left s).base.toNat % 8 = 0
  poolAligned : (modulusTable s).base.toNat % 8 = 0

theorem NegRoom.enter (h : NegRoom wa a) (args : CallArgs a t)
    (live : t.ms = none) (st : Preserved wa a t)
    (link : X86.canonical (t.mem.readSize .q (t.regs.get .rsp)) = true)
    (valid : BlsG2Neg.ValidCoordinate (readFp2 (byteView t.mem) (t.regs.get .rdi)).bytes) :
    NegReady a.rip wa t := by
  have stk : scratch t = scratch a := by rw [scratch, scratch, args.sp]
  have lnk : outerLink t = outerLink a := by rw [outerLink, outerLink, args.sp]
  have inp : left t = left a := by rw [left, left, args.first]
  have out : destination t = destination a := by rw [destination, destination, args.second]
  have pool : modulusTable t = modulusTable a := by rw [modulusTable, modulusTable, args.pc]
  have addr (i : NegImage) : i.address t = i.address a := by
    cases i <;> simp only [BlsFp2NegStandard.X86_64.Image.address, args.pc]
  refine ⟨args.pc, ⟨live, ?_, ?_, ?_, link, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [args.pc]; exact h.target
  · rw [args.pc]; exact h.lowerReturn
  · rw [args.pc]; exact h.upperReturn
  · rw [out]; exact h.dstValid
  · rw [inp]; exact h.leftValid
  · rw [pool]; exact h.poolValid
  · rw [stk]; exact h.scratchValid
  · rw [lnk]; exact h.returnValid
  · rw [stk, inp]; exact h.scratchLeft
  · rw [stk, out]; exact h.scratchResult
  · rw [stk, pool]; exact h.scratchPool
  · rw [stk, lnk]; exact h.scratchReturn
  · rw [out, pool]; exact h.resultPool
  · rw [out, lnk]; exact h.resultReturn
  · rw [out, inp]; exact h.leftDisjoint
  · rw [neg_coefficients] at valid
    exact coeffs_valid rfl valid
  · rw [pool]
    exact (st.limbs _ h.poolValid h.poolFixed (by exact Nat.le_refl _)).trans h.pool
  · intro i
    rw [addr]
    exact st.code (h.valid i) (h.frozen i) (h.placed.image i)
  · intro i
    rw [addr]
    exact h.placed.code i
  · rw [inp]; exact h.grants.left
  · rw [pool]; exact h.grants.pool
  · rw [stk]; exact h.grants.stackRead
  · rw [stk]; exact h.grants.stackWrite
  · rw [out]; exact h.grants.resultWrite
  · rw [lnk]; exact h.grants.outer

structure NegInputs (fast : Bool) (base : Val) (wa : Authority) (a : Cpu) : Prop where
  room : NegRoom wa (callSlots fast base .negate a)
  call : CallAccess fast base .negate wa a
  valid : (pointRegion (a.regs.get .rbp)).Valid
  stackExtent : (Region.mk (a.regs.get .rsp - 72#64) 72).Valid
  scratchSeparate : (pointRegion (a.regs.get .rbp)).Disjoint (Region.mk (a.regs.get .rsp - 72#64) 72)

theorem Invoke.neg_input (h : Invoke fast base .negate wa a s args t) (p : Decision fast base wa a ev s x z) :
    (readFp2 (byteView t.mem) (t.regs.get .rdi)).bytes = z := by
  simp only [h.child.step.first, CallSite.first, h.child.before.stack]
  exact (h.child.coord_eq 96 (by decide)).trans p.second

theorem Invoke.neg_ready (h : Invoke fast base .negate wa a s args t) (p : Decision fast base wa a ev s x z)
    (room : NegInputs fast base wa a) (valid : BlsG2Neg.ValidCoordinate z) :
    NegReady (CallSite.negate.target fast base) wa t :=
  room.room.enter h.child.slots h.child.step.live h.kept h.link (by rw [h.neg_input p]; exact valid)

theorem AtChild.neg_public (p : AtChild fast base .negate a s u) (q : AtChild fast base .negate b t v)
    (same : a.regs.get .rsp = b.regs.get .rsp) (dest : a.regs.get .rbp = b.regs.get .rbp) :
    SamePublic u v := by
  refine ⟨p.step.pc.trans q.step.pc.symm, ?_, ?_, ?_, p.step.link.trans q.step.link.symm⟩
  · rw [p.step.stack, q.step.stack, p.before.stack, q.before.stack, same]
  · simp only [destination, p.step.second, q.step.second, CallSite.second, p.before.output, q.before.output, dest]
  · simp only [left, p.step.first, q.step.first, CallSite.first, p.before.stack, q.before.stack, same]

#print axioms NegRoom.enter
#print axioms Invoke.neg_input
#print axioms Invoke.neg_ready
#print axioms AtChild.neg_public

end Crypto.BlsG2Uncompress.X86_64
