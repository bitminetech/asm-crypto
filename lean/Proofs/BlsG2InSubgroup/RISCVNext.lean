import Proofs.BlsG2InSubgroup.RISCVCursor

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 7500000

namespace Crypto.BlsG2InSubgroup.RISCV64
open Crypto.RISCV64 (CPU Reg Addr Access)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute observations DataGrants)
open Crypto.BlsG2InSubgroupImage
open Crypto.Baseline (Region)
open Crypto.HMACSHA256.ARM64 (writeWords read64_eq_of_cells writeWords_word writeWords_outside)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlot frameSlots)

open Crypto.RISCV64 (MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.RISCV64 (BorrowAgreement)
open Crypto.RISCV64.Linked (Loaded Replay Scheduled)
open Crypto.Keccak256 (byteLength)

variable {scope : BorrowScope} {p : Addr} {P : Addr → Prop}
  {env : MemorySchedule P} {tick : Nat} {m m' : Machine}
  {s t : CPU} {e f : Trace} {base : Addr}

variable {entry u v a b : CPU} {ctx : Ambient scope} {last : Machine}

open Crypto.BlsG2Double (pointRegion readPoint decode)
open Crypto.BlsG2Mul (Holds Canonical)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.ARM64.Imported (caller_region_read caller_region_write caller_region_contains_offset)
open Crypto.BlsG2Mul.Standard.RISCV64 (Suffix)

open Crypto.BlsFp6Mul.RISCV64 (view view_mem restrictMem restricted_scope restricted_exec)
open Crypto.BlsG2Mul.Standard.RISCV64 (clipped_loaded)
open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.RISCV64.Linked (fragment_replay checkFragment)
open Crypto.ARM64.Imported (allPerm_true_iff)

variable {c : Resources base} {i : Nat} {n : Site}

variable {d : Resources base} {env : c.Environment} {env' : d.Environment}

structure Same (s t : CPU) : Prop where
  pc : s.pc = t.pc
  stack : s.reg 2 = t.reg 2
  src : s.reg 10 = t.reg 10
  work : s.reg 11 = t.reg 11
  link : s.reg 1 = t.reg 1

theorem Same.loc_eq (h : Same s t) : loc s = loc t := by
  simp only [loc,h.src,h.stack]

theorem Same.frame_eq (h : Same s t) : frame s = frame t := by
  simp only [frame,h.stack]

theorem Stage.public (x : Stage env n s e) (y : Stage env' n t f) (same : Same c.cpu d.cpu) :
    Public (op n).callee s t := by
  refine public_args (l := loc c.cpu) (o := op n) ?_ ?_ ?_ x.args ?_
  · rw [x.nested.pc,y.nested.pc,same.pc]
  · rw [x.nested.sp,y.nested.sp,same.stack]
  · rw [x.link,y.link,same.pc]
  · rw [same.loc_eq];exact y.args

def Stage.start (x : Stage env n s e) (run : History env e m s a) : Start c.cpu s :=
  ⟨env.toAmbient,0+e.length,m,a,run.live,x.nested.program⟩

theorem return_bank (r : BlsG1Double.RISCV64.ReturnFacts s t) : bank t = bank s := by
  have x : t.reg 18 = s.reg 18 := r.saved 3
  have y : t.reg 19 = s.reg 19 := r.saved 4
  have z : t.reg 9 = s.reg 9 := r.saved 2
  simp only [bank,x,y,z]

theorem Stage.progress (x : Stage env n s e) (run : History env e m s a)
    (path : Retired c.cpu env.toAmbient (0+e.length) m s a f m' t b)
    (y : Outcome (op n).callee s t) : Cursor env (n.val+1) t (e ++ f) := by
  have r := y.caller
  refine ⟨⟨m',b,run.append path⟩, x.nested.toStable.advance path.path ?_,
    r.pc.trans x.link,r.sp.trans (by rw [show s.reg 2#5 = _ from x.nested.sp,depth_next]),
    Eq.trans (show t.reg 20 = s.reg 20 from r.saved 5) x.flag,
    x.untouched.trans (fun i _ => r.saved i),?_,x.platform.trans y.platform,
    (return_bank r).trans x.bankEq,?_⟩
  · intro p hp
    refine y.frame p (fun hs => hp (.inl (x.nested.inside p hs))) ?_
    intro w
    obtain ⟨i,hi,here⟩ := Arguments.written x.args w
    have safe : ∀ j : Site, (op j).writes .input = false := by decide +kernel
    have ne : i ≠ .input := by intro eq; rw [eq,safe] at hi; contradiction
    exact hp (.inl (c.inStack i ne p here))
  · intro p hit
    refine Eq.trans (y.frame p (fun hs => x.nested.away p ⟨hs,hit⟩) ?_) (x.saved p hit)
    intro w
    obtain ⟨i,_,here⟩ := Arguments.written x.args w
    exact c.savedApart i p ⟨hit,here⟩
  · exact y.progress x.args x.values c.layout.valid c.layout.apart
      (fun i safe p hit => x.nested.safe i safe p hit.symm)

theorem Stage.next (x : Stage env n s e) (run : History env e m s a)
    (y : Completed (x.start run) (op n).callee f) :
    ∃ t, Cursor env (n.val+1) t (e ++ f) := by
  obtain ⟨_,_,t,path,out⟩ := y
  exact ⟨t,x.progress run path out⟩

#print axioms Stage.next
end Crypto.BlsG2InSubgroup.RISCV64
