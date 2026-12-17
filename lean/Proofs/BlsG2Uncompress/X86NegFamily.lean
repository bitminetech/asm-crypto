import Proofs.BlsG2Uncompress.X86ZPair
import Proofs.BlsFp2NegStandard.X86Equal

set_option maxRecDepth 25000
set_option maxHeartbeats 940000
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

abbrev NegImage := Crypto.BlsFp2NegStandard.X86_64.Image

def negFragment (image : NegImage) (base : Val) : Family Unit :=
  { wrapperFamily base with bytes := fun _ => image.bytes, decoder := fun _ => image.decoder }

def negFamily (base : Val) : Family (Unit ⊕ Unit) :=
  sumFamily (negFragment .wrapper base) (negFragment .coefficient (calleeAddr base))

theorem neg_segment {image : NegImage} {ops : List Instr}
    (path : Replay image.decoder image.bytes base ra s ops ev t) :
    LinkedReplay (negFragment image base) ra s ev t := by
  induction path with
  | nil => exact .nil _
  | step live fetched form observed grants _ ih =>
    exact .step (family := negFragment image base) (r := ()) live fetched (.localInstruction form) observed grants ih

theorem neg_path (path : Path a ra s ev t) :
    LinkedReplay (negFamily a.rip) ra s ev t := by
  induction path with
  | nil => exact .nil _
  | segment image front _ ih =>
    cases image
    · exact ((neg_segment (image := .wrapper) front).sumLeft _).append ih
    · exact ((neg_segment (image := .coefficient) front).sumRight _).append ih
  | @call curr out events hi live fetched pc target grants _ ih =>
    have effect := Crypto.BlsFp2NegStandard.X86_64.call_effect a.rip hi curr live pc target
    rw [← effect] at ih
    exact .step (family := negFamily a.rip) (r := .inl ()) live fetched (.call _) rfl grants ih

theorem neg_coefficients (s : Cpu) (addr : Val) :
    readFp2 (byteView s.mem) addr = readCoefficients s addr := by
  simp only [readFp2, ← native_limbs]
  rfl

structure NegCall (base : Val) (ra : Authority) (s : Cpu) (ev : List Event) (t : Cpu) : Prop where
  path : LinkedReplay (negFamily base) ra s ev t
  frame : CallFrame s t
  value : (readFp2 (byteView t.mem) (s.regs.get .rsi)).bytes =
    packed (BlsFp2NegStandard.reference (readFp2 (byteView s.mem) (s.regs.get .rdi)).bytes)
  outside : ∀ p, ¬(destination s).Contains p → ¬(scratch s).Contains p → t.mem.read p = s.mem.read p

theorem neg_call (bnd : Boundary s) (pc : s.rip = base) (path : Path s ra s ev (fullRun s)) :
    NegCall base ra s ev (fullRun s) := by
  have linked := neg_path path
  rw [pc] at linked
  have fin := serial s bnd
  refine ⟨linked, ⟨fin.pc, fin.stack, fin.live, fin.saved⟩, ?_, ?_⟩
  · rw [neg_coefficients, neg_coefficients]
    exact bytes_of_values ((congrArg Coefficients.values (final_words s bnd)).trans
      (BlsFp2NegStandard.coefficients_reference _ bnd.leftBound))
  · intro p out scratchSpace
    have frame : (fullRun s).mem.read p = (highReturn s).mem.read p := by
      have memory := fin.memory.trans (upper_effect s bnd).memory.symm
      simpa only [Crypto.X86_64.byteView_read] using congrArg (fun m : Arm64.Memory => m.read8 p) memory
    exact frame.trans (outside_scratch_and_output s bnd p
      (caller_outside_delta _ bnd.dstValid p out)
      (caller_outside_delta _ bnd.scratchValid p scratchSpace))

structure NegReady (base : Val) (ra : Authority) (s : Cpu) : Prop where
  pc : s.rip = base
  boundary : Boundary s
  placed : Placed s s ra
  grants : Grants s ra

theorem neg_pair (l : NegReady base ra s) (r : NegReady base rb t) (same : SamePublic s t) :
    ∃ e u v, e.length = 97 ∧ NegCall base ra s e u ∧ NegCall base rb t e v := by
  obtain ⟨p, route, one⟩ := Crypto.BlsFp2NegStandard.X86_64.run l.boundary l.placed l.grants
  obtain ⟨q, route', two⟩ := Crypto.BlsFp2NegStandard.X86_64.run r.boundary r.placed r.grants
  have equal := public_trace route route' l.boundary r.boundary same
  have second := neg_call r.boundary r.pc two
  rw [← equal] at second
  exact ⟨_, _, _, route.count, neg_call l.boundary l.pc one, second⟩

#print axioms neg_segment
#print axioms neg_path
#print axioms neg_coefficients
#print axioms neg_call
#print axioms neg_pair

end Crypto.BlsG2Uncompress.X86_64
