import Proofs.BlsPairingCheck.X86Initialize

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.KzgBitReversal.X86_64 (move)
open Crypto.BlsMillerLoop (Stack Dispatch Within Unchanged)
open Crypto.BlsMillerLoop.X86_64 (Carried Returned entered entered_saved call_sp)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
variable [FeatureProfile]
open Crypto.BlsMillerLoop.X86_64 (CanRead CanWrite)
open Crypto.BlsFp6Mul.X86_64 (Subset)

variable {start s t u : X86.Cpu} {auth : Authority} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
variable {other : X86.Cpu} {rights : Authority}
open Crypto.BlsFp12CyclotomicPow.X86_64 (observations Grants)
open Crypto.KzgBitReversal.X86_64 (immediate)
open Crypto.BlsFp12CyclotomicPow.X86_64 (observed)

variable {q : Probe} {j : Nat} {a : Word}
open Crypto.ARM64.Imported (caller_region_read)
open Crypto.BlsFp12CyclotomicPow.X86_64 (clear)
open Crypto.BlsMiller (Allows)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsMillerLoop (OneAccess)
open Crypto.ARM64.Imported (caller_region_write)
open Crypto.Poly1305.X86_64 (saveWord)
open Crypto.BlsFp12CyclotomicPow.X86_64 (observed)
open Crypto.BlsFp12Mul (values)
open Crypto.BlsFp12CyclotomicPow (oneValue)

variable {xs : List Pair} {answer : Bool}
open Crypto.BlsPairingCheck.Image
open Crypto.BlsMillerLoop.X86_64 (SeedBlock)
open Crypto.BlsFp12CyclotomicPow.ARM64 (initializeOne)
open Crypto.BlsMillerLoop (CopyAccess)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsFp12Conjugate.X86_64 (src dst)
open Crypto.BlsFp12CyclotomicPow.X86_64 (copyOneWord zeroWord)
open Crypto.BlsMillerLoop.X86_64 (relative_one)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsMillerLoop.X86_64 (limb_grants clear_grants zero_fill limb_copy)

structure SamePublic (s t : X86.Cpu) : Prop where
  pc : s.rip = t.rip
  sp : s.regs.get .rsp = t.regs.get .rsp
  link : s.mem.readSize .q (s.regs.get .rsp) = t.mem.readSize .q (t.regs.get .rsp)
  args : buffers s = buffers t

omit [FeatureProfile] in
theorem SamePublic.frame (h : SamePublic s t) : stack s = stack t := by
  unfold stack;rw [h.sp]

omit [FeatureProfile] in
theorem SamePublic.related (h : SamePublic start other) : Related start other :=
  ⟨h.pc,h.frame⟩

def bodyBound (n : Nat) := 148 + computeBound n

theorem body_pair (h : Related start other) (d : Inputs start auth l xs) (e : Inputs other rights l xs)
    (a : Cursor start auth l 33 0 l.count 0 s) (b : Cursor other rights l 33 0 l.count 0 t) :
    ∃ u z es, es.length ≤ bodyBound l.count ∧
      Computed start auth l (reference xs) s es u ∧ Computed other rights l (reference xs) t es z := by
  obtain ⟨front,p,r,one⟩ := a.seed d.one
  obtain ⟨head,q,m,two⟩ := b.seed e.one
  have common := Cursor.common h a b
  have agree : SeedPublic s t :=
    ⟨common.1,common.2,a.ptrs.work.trans b.ptrs.work.symm,a.active.live,b.active.live⟩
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

def instructionBound (n : Nat) := 13 + bodyBound n + 8

theorem serial (a : Begin start auth) (b : Begin other rights) (same : SamePublic start other)
    (d : Inputs start auth (buffers start) xs) (e : Inputs other rights (buffers other) xs) :
    ∃ u z es, es.length ≤ instructionBound (buffers start).count ∧
      Path start auth start es u ∧ Path other rights other es z ∧ Outcome start u xs ∧ Outcome other z xs := by
  obtain ⟨p,r⟩ := a.capture
  obtain ⟨q,m⟩ := b.capture
  have h := same.related
  rw [← Begin.capture_public h a b same.args] at q
  rw [← same.args] at m e
  obtain ⟨u,z,back,limit,x,y⟩ := body_pair h d e r m
  rw [same.args] at y
  have left := a.before x
  have right := b.before y
  obtain ⟨first,v⟩ := left.releasePath a.exitData
  obtain ⟨last,w⟩ := right.releasePath b.exitData
  rw [← BeforeReturn.public h left right] at last
  refine ⟨_,_,_,?_,(p.append x.path).append first,(q.append y.path).append last,v,w⟩
  rw [List.length_append,List.length_append,capture_size,release_size]
  exact Nat.add_le_add_right (Nat.add_le_add_left limit _) _

#print axioms SamePublic.frame
#print axioms SamePublic.related
#print axioms body_pair
#print axioms serial

end Crypto.BlsPairingCheck.X86_64
