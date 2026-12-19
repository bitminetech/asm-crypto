import Proofs.BlsPairingCheck.ARMInitialize

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.BlsMillerLoop (Stack Dispatch Within Unchanged)
open Crypto.BlsMillerLoop.ARM64 (Carried Returned entered entered_saved call_sp)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)

variable {start s t u : Arm64.State} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
variable {other : Arm64.State}
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Arm64 (Instr)
open Crypto.ARM64.Imported (instructionObservation dataAccesses addWithCarry64_sub)
open Arm64

variable {q : Probe} {j : Nat} {a : Word}
open Crypto.ARM64.Imported (caller_region_read)
open Crypto.BlsMiller (Allows)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsMillerLoop (OneAccess)
open Crypto.ARM64.Imported (caller_region_write)
open Crypto.BlsFp12Mul (values)
open Crypto.BlsFp12CyclotomicPow (oneValue)

variable {xs : List Pair} {answer : Bool}
open Crypto.BlsPairingCheck.Image
open Crypto.BlsMillerLoop.ARM64 (SeedBlock)
open Crypto.BlsFp12CyclotomicPow.ARM64 (initializeOne)
open Crypto.BlsMillerLoop (CopyAccess)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsFp12Conjugate.ARM64 (pairSource pairTarget)
open Crypto.BlsFp12CyclotomicPow.ARM64 (pairCopy zeroPair)
open Crypto.BlsG1Neg.ARM64 (pairEventsSeries)
open Crypto.BlsFp12CyclotomicPow.ARM64 (writeZeroEvents)
open Crypto.BlsMillerLoop.ARM64 (paired_copy paired_zero pair_events clear_events)

structure SamePublic (s t : Arm64.State) : Prop where
  pc : s.pc = t.pc
  sp : s.sp = t.sp
  link : s.readReg64 .lr = t.readReg64 .lr
  args : buffers s = buffers t


theorem SamePublic.frame (h : SamePublic s t) : stack s = stack t := by
  unfold stack;rw [h.sp]

theorem SamePublic.related (h : SamePublic start other) : Related start other :=
  ⟨h.pc,h.frame⟩

def bodyBound (n : Nat) := 43 + computeBound n

theorem body_pair (h : Related start other) (d : Inputs start l xs) (e : Inputs other l xs)
    (a : Cursor start l 52 0 l.count 0 s) (b : Cursor other l 52 0 l.count 0 t) :
    ∃ u z es, es.length ≤ bodyBound l.count ∧
      Computed start l (reference xs) s es u ∧ Computed other l (reference xs) t es z := by
  obtain ⟨front,p,r,one⟩ := a.seed d.one
  obtain ⟨head,q,m,two⟩ := b.seed e.one
  have common := Cursor.common h a b
  have agree : SeedPublic s t :=
    ⟨common.1,common.2,a.ptrs.work.trans b.ptrs.work.symm⟩
  have events := agree.one p q
  rw [← events] at head
  obtain ⟨u,z,back,limit,x,y⟩ := Cursor.compute h d e r m one two
  refine ⟨u,z,oneEvents s ++ back,?_,⟨front.path.append x.path,x.active,
    front.fixed.trans x.fixed,x.pc,x.value,?_,front.impact.saved.trans x.saved⟩,
    ⟨head.path.append y.path,y.active,head.fixed.trans y.fixed,y.pc,y.value,?_,
      head.impact.saved.trans y.saved⟩⟩
  · rw [List.length_append,init_length]
    exact Nat.add_le_add_left limit _
  · exact fun p no => (x.outside p no).trans (front.impact.keeps p (fun z => no (.inr z)))
  · exact fun p no => (y.outside p no).trans (head.impact.keeps p (fun z => no (.inr z)))

def instructionBound (n : Nat) := 13 + bodyBound n + 7

theorem serial (a : Begin start) (b : Begin other) (same : SamePublic start other)
    (d : Inputs start (buffers start) xs) (e : Inputs other (buffers other) xs) :
    ∃ u z es, es.length ≤ instructionBound (buffers start).count ∧
      Path start.pc start es u ∧ Path other.pc other es z ∧ Outcome start u xs ∧ Outcome other z xs := by
  obtain ⟨p,r⟩ := a.capture
  obtain ⟨q,m⟩ := b.capture
  have h := same.related
  rw [← Begin.capture_public h a b same.args] at q
  rw [← same.args] at m e
  obtain ⟨u,z,back,limit,x,y⟩ := body_pair h d e r m
  rw [same.args] at y
  have left := a.before x
  have right := b.before y
  obtain ⟨first,v⟩ := left.releasePath
  obtain ⟨last,w⟩ := right.releasePath
  rw [← BeforeReturn.public h left right same.link] at last
  refine ⟨_,_,_,?_,(p.append x.path).append first,(q.append y.path).append last,v,w⟩
  rw [List.length_append,List.length_append,capture_size,release_size]
  exact Nat.add_le_add_right (Nat.add_le_add_left limit _) _

#print axioms SamePublic.frame
#print axioms SamePublic.related
#print axioms body_pair
#print axioms serial

end Crypto.BlsPairingCheck.ARM64
