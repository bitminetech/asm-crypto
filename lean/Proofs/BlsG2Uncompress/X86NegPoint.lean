import Proofs.BlsG2Uncompress.X86NegRoom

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

abbrev CompletedImage (fast : Bool) := SignedImage fast ⊕ Unit ⊕ Unit

def completedFamily (fast : Bool) (base : Val) : Family (CompletedImage fast) :=
  sumFamily (signedFamily fast base) (negFamily (CallSite.negate.target fast base))

theorem wrapper_completed (path : LinkedReplay (profileWrapperFamily fast base) ra s ev t) :
    LinkedReplay (completedFamily fast base) ra s ev t := ((wrapper_root path).sumLeft _).sumLeft _

theorem NegInputs.link_away (room : NegInputs fast base wa a) {addr : Val}
    (inside : (pointRegion (a.regs.get .rbp)).Contains addr) :
    8 ≤ (addr - (a.regs.get .rsp - 8#64)).toNat := by
  have pos : a.regs.get .rsp - 8#64 = a.regs.get .rsp - 72#64 + 64#64 := by bv_omega
  rw [pos]
  have valid := slice_valid _ 64 8 room.stackExtent (by change 64 + 8 ≤ 72; decide) (by decide)
  exact caller_outside_delta _ valid addr (fun hit => room.scratchSeparate addr
    ⟨inside, slice_inside _ 64 8 room.stackExtent (by change 64 + 8 ≤ 72; decide) (by decide) addr hit⟩)

theorem NegCall.kept (call : NegCall (CallSite.negate.target fast base) wa t trail u)
    (h : AtChild fast base .negate a s t) (room : NegInputs fast base wa a)
    (addr : Val) (inside : (pointRegion (a.regs.get .rbp)).Contains addr)
    (apart : ¬(Region.mk (a.regs.get .rbp + 96#64) 96).Contains addr) :
    (byteView u.mem).cells addr = (byteView s.mem).cells addr := by
  have dst : ¬(destination t).Contains addr := by
    simp only [destination, h.step.second, CallSite.second, h.before.output]
    exact apart
  have stk : ¬(scratch t).Contains addr := by
    simp only [scratch, h.step.stack, h.before.stack, BitVec.sub_sub]
    intro hit
    apply room.scratchSeparate addr
    refine ⟨inside, ?_⟩
    change (a.regs.get .rsp - 72#64).toNat ≤ addr.toNat ∧
      addr.toNat < (a.regs.get .rsp - 72#64).toNat + 64 at hit
    simp only [Region.Contains]; omega
  have before : (byteView u.mem).cells addr = (byteView t.mem).cells addr := by
    simp only [byteView, Arm64.Memory.ofFn, call.outside addr dst stk]
  rw [before, h.step.memory, byteView_write64, h.before.stack]
  exact Crypto.ARM64.Imported.write64_cells_outside _ _ _ _ (room.link_away inside)

theorem NegCall.point (call : NegCall (CallSite.negate.target fast base) wa t trail u)
    (h : Invoke fast base .negate wa a s args t) (room : NegInputs fast base wa a)
    (p : Decision fast base wa a ev s x z) :
    readPoint (byteView u.mem) (a.regs.get .rbp) = ⟨x, packed (BlsFp2NegStandard.reference z), one⟩ := by
  have value := call.value
  rw [h.neg_input p] at value
  simp only [h.child.step.second, CallSite.second, h.child.before.output] at value
  have keep := call.kept h.child room
  have fit : 192 + 96 ≤ (pointRegion (a.regs.get .rbp)).bytes := by change 192 + 96 ≤ 288; decide
  have low := slices_disjoint _ 0 96 96 96 room.valid (by decide) (by omega) (by decide) (by decide)
  have high := slices_disjoint _ 96 96 192 96 room.valid (by decide) fit (by decide) (by decide)
  have first : readFp2 (byteView u.mem) (a.regs.get .rbp + 0#64) =
      readFp2 (byteView s.mem) (a.regs.get .rbp + 0#64) :=
    Crypto.BlsFp6Neg.fp2_bytes_agree _ _ (slice_valid _ 0 96 room.valid (by omega) (by decide))
      (fun addr hit => keep addr (slice_inside _ 0 96 room.valid (by omega) (by decide) addr hit)
        (fun other => low addr ⟨hit, other⟩))
  have last : readFp2 (byteView u.mem) (a.regs.get .rbp + 192#64) =
      readFp2 (byteView s.mem) (a.regs.get .rbp + 192#64) :=
    Crypto.BlsFp6Neg.fp2_bytes_agree _ _ (slice_valid _ 192 96 room.valid fit (by decide))
      (fun addr hit => keep addr (slice_inside _ 192 96 room.valid fit (by decide) addr hit)
        (fun other => high addr ⟨other, hit⟩))
  rw [BitVec.add_zero] at first
  have old := p.point
  simp only [readPoint, BlsG2Neg.Point.mk.injEq] at old ⊢
  rw [first, last]
  exact ⟨old.1, value, old.2.2⟩

#print axioms wrapper_completed
#print axioms NegInputs.link_away
#print axioms NegCall.kept
#print axioms NegCall.point

end Crypto.BlsG2Uncompress.X86_64
