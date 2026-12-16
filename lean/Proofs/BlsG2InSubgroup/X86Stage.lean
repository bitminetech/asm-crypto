import Proofs.BlsG2InSubgroup.X86Cursor

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 6500000

namespace Crypto.BlsG2InSubgroup.X86_64
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsG2Mul.Standard.X86_64 (parentTrace callAt called)
open Crypto.BlsG2InSubgroupImage
open Crypto.X86_64 (Event DataByte byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (DataGrants CodeAuthority)
open Crypto.BlsG2Double.X86_64 (FeatureProfile)


open Crypto.X86_64 (Environment ReportedAccess platformState)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.BlsG2Double.X86_64 (hasADX)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.BlsFp6Mul.X86_64 (Subset)
open Crypto.BlsG2Double (pointRegion pointValue readPoint decode)
open Crypto.BlsG2Mul (Canonical Holds)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.Keccak256 (byteLength)
variable [FeatureProfile]
variable {base : Val} {a b : Authority} {s t u : Cpu} {e f : Trace} {wide : BorrowScope}

open Crypto.X86_64 (savedReg)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
variable {k : Callee}

open Crypto.BlsG2Mul.Standard.X86_64 (CanRead CanWrite)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.X86_64 (pushedMemory savedBase)

variable {c d : Resources base} {i j : Slot} {r : Region} {n : Site}

open Crypto.X86_64 (byteView_write64 byteView_read64)
open Crypto.HMACSHA256.X86_64 (frame_saved_outside frame_saved_memory)
open Crypto.Poly1305.X86_64 (enteredCaller caller_enter_execution entered_caller_state callerStack)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.BlsG1Add.ARM64 (word_store_outside)
open Crypto.BlsFp6Mul.X86_64 (byte_from_cells)

structure Stage (c : Resources base) (n : Site) (s : Cpu) (e : Trace) : Prop where
  path : Walk base c.authority (scopeAt base c.cpu) c.cpu e s
  nested : Nested c s (op n).callee
  ret : link s = atIndex base (n.val+1)
  args : Args (loc c.cpu) s (op n)
  saved : Saved c.cpu s
  bankEq : bank s = loc c.cpu
  flag : s.regs.get .r13 = c.cpu.regs.get .rsi
  values : Tracks (loc c.cpu) (inputPoint c.cpu) n.val (byteView s.mem)

theorem Cursor.writable (x : Cursor c n.val s e) (p : Val)
    (hit : DataByte ⟨true,s.regs.get .rsp-8#64,8⟩ p) : canonical p = true ∧ c.clip.writable p := by
  obtain ⟨j,fit,rfl⟩ := hit
  apply c.stackWrite _ ∘ c.link_inside _
  rw [x.sp,← link_base]
  exact caller_region_contains_offset _ c.link_valid _ fit

theorem stage_of_ready (x : Cursor c n.val s e) (r : Ready base n s t)
    (path : LinkedReplay (family base) c.clip s f t) :
    Stage c n t (e ++ f) := by
  have keep (p : Val) (away : ¬(childLink c.cpu).Contains p) :
      (byteView t.mem).cells p = (byteView s.mem).cells p := by
    rw [r.memory,byteView_write64,x.sp,← link_base]
    exact word_store_outside _ _ _ c.link_valid away
  have stable : Stable c t := ⟨r.live,fun p hp =>
    (byte_from_cells (keep p (fun hit => hp (.inl (c.link_inside p hit))))).trans (x.outside p hp)⟩
  have rsp : t.regs.get .rsp = (childLink c.cpu).base := by rw [r.sp,x.sp,link_base]
  have ret : link t = atIndex base (n.val+1) := by rw [link,r.sp,r.memory,readSize_writeSize_q]
  refine ⟨x.path.append (c.walk path),⟨stable,r.pc,rsp,by rw [ret];exact c.links n⟩,ret,?_,?_,
    r.bankEq.trans x.bankEq,r.flag.trans x.flag,?_⟩
  · rw [←x.bankEq];exact r.args
  · intro p hit
    exact (byte_from_cells (keep p (fun j => c.link_saved p ⟨j,hit⟩))).trans (x.saved p hit)
  · intro i init
    exact (x.values i init).preserve (c.layout.valid i)
      (fun p hp => keep p (fun z => c.linkApart i p ⟨z,hp⟩))

theorem Cursor.stage (x : Cursor c n.val s e) :
    Stage c n (prepare base n s) (e ++ prefixEvents n s) :=
  stage_of_ready x (ready base n s x.live)
    (site n s x.pc x.live (c.targets _) x.code c.access (x.writable (n := n)))

theorem Stage.next (x : Stage c n s e) (y : Outcome base c.authority (scopeAt base c.cpu) (op n).callee s t f) :
    Cursor c (n.val+1) t (e ++ f) := by
  refine ⟨⟨y.live,?_⟩,x.path.append y.path,y.pc.trans x.ret,?_,?_,
    y.bankEq.trans x.bankEq,(y.saved 3).trans x.flag,y.progress x.args x.values c.layout.valid c.layout.apart
      (fun i p hit => x.nested.apart i p hit.symm)⟩
  · intro p hp
    refine Eq.trans (y.frame p (fun hs => hp (.inl (x.nested.inside p hs))) ?_) (x.nested.outside p hp)
    intro w
    obtain ⟨i,hi,here⟩ := Arguments.written x.args w
    have safe : ∀ j : Site, (op j).writes .input = false := by decide +kernel
    have ne : i ≠ .input := by intro eq; rw [eq,safe] at hi; contradiction
    exact hp (c.workGrant ne here)
  · rw [y.stack,x.nested.sp,link_base,BitVec.sub_add_cancel]
  · intro p hit
    refine Eq.trans (y.frame p (fun hs => x.nested.away p ⟨hs,hit⟩) ?_) (x.saved p hit)
    intro w
    obtain ⟨i,_,here⟩ := Arguments.written x.args w
    exact c.savedApart i p ⟨hit,here⟩

#print axioms Stage.next
#print axioms Cursor.stage
end Crypto.BlsG2InSubgroup.X86_64
