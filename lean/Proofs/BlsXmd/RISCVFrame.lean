import Proofs.BlsXmd.RISCVAfter
import Proofs.BlsXmd.RISCVSliceCopy

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000
namespace Crypto.BlsXmd.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access Instruction Width Branch Memory)
open Crypto.Poly1305.RISCV64 (Op checkFragment fragment_replay Replay execute CodeGrants
  loaded DataGrants)
open Crypto.HMACSHA256.RISCV64 (enterCode returnCode enteredFrame restoredFrame)

open Crypto.Poly1305.RISCV64 (observations dataEvents data_grants_of_events)
open Crypto.RISCV64 (reg_zero reg_put reg_write memory_write pc_write reg_advance pc_advance)
open Crypto.BlsXmd.ARM64 (addr addr_add addr_ne addr_succ Writes Holds)
open Crypto.ARM64.Imported (canRead_write8 canWrite_write8 perm_write8 cells_write8_outside read8_write8)


open Crypto.RISCV64 (CallerEntry CallResult FrameResult ImageExecution PermittedPath callCode
  callSteps call_instruction_count callerInput callerOutput callerStack callerImage callBorrow
  BorrowAgreement MemorySchedule memoryEvent accessTrace SamePublicCall)
open Crypto.HMACSHA256.RISCV64 (ShaCode ShaResources establish_sha_entry shaInstructionEvents
  sha_instruction_events_public sha_events_flatten ScopedPermissions)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.Baseline (Region BorrowScope CallAccess)
open Crypto.RISCV64.SailPort
open EthLib.Cryptography.Hash.Sha256 renaming hash → sha

open Crypto.BlsFp6Mul.RISCV64 (view view_mem view_pc view_register restrictMem restricted_scope
  restricted_read64 restricted_read8 restricted_read restricted_write restricted_exec)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (caller_region_contains_offset canExec_cells_eq read8_of_cell allPerm_true_iff)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.Kzg.Challenge.RISCV64 (restore_replay)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid regionSlice regionSlice_inside
  regionSlice_valid regionSlices_disjoint)
open Crypto.BlsXmd.ARM64 (part_mem part_byte Same)

open Crypto.BlsXmd.ARM64 (addr_aligned)
open Crypto.RISCV64 (entryStack)



variable {c : Context} {p : Plan c} {s t u : CPU} {i j n : Nat} {dst : Bool}
  {site : HashSite} {events trace : Events} {a : ByteArray}

structure Plain (s t : CPU) : Prop where
  gp : t.reg 3#5 = s.reg 3#5
  tp : t.reg 4#5 = s.reg 4#5

structure Frame (p : Plan c) (s t : CPU) : Prop extends Plain s t where
  away : ∀ r : Region, r.Disjoint (stackRegion p.sp 480) → r.Disjoint p.work →
    r.Disjoint p.uniform → Same s.mem t.mem r

theorem Plain.trans (h : Plain s t) (g : Plain t u) : Plain s u :=
  ⟨g.gp.trans h.gp,g.tp.trans h.tp⟩

theorem Frame.trans (h : Frame p s t) (g : Frame p t u) : Frame p s u :=
  ⟨h.toPlain.trans g.toPlain,fun r a b d => (h.away r a b d).trans (g.away r a b d)⟩

theorem Plain.unchanged (h : Plain s t) (eq : t.mem = s.mem) : Frame p s t :=
  ⟨h,by intro r _ _ _;rw [eq];exact Same.refl _ _⟩

theorem Plain.work (h : Plain s t) (w : Writes s.mem t.mem (addr p.work.base i) n)
    (size : i+n ≤ p.work.bytes) : Frame p s t :=
  ⟨h,fun _ _ sep _ => w.apart p.window.valid size sep⟩

theorem Plain.out (h : Plain s t) (w : Writes s.mem t.mem (addr p.uniform.base i) n)
    (size : i+n ≤ p.uniform.bytes) : Frame p s t :=
  ⟨h,fun _ _ _ sep => w.apart p.valid size sep⟩

theorem copy_plain (path : Prefix dst s t n i) : Plain s t :=
  ⟨path.other _ (by decide) (by decide) (by cases dst <;> decide) (by decide),
   path.other _ (by decide) (by decide) (by cases dst <;> decide) (by decide)⟩

theorem call_frame (h : Stable p (c.cpu s)) (run : c.Call s t site a events) :
    Frame p (c.cpu s) (c.cpu t) :=
  ⟨⟨kept_reg run 3 (by decide),kept_reg run 4 (by decide)⟩,fun r a b _ => call_away h run r a b⟩

structure Progress (p : Plan c) (s : CPU) (i : Nat) : Prop where
  stable : Stable p s
  material : Material p s.mem
  output : Published p s.mem i
  active : i < rounds p.n
  counter : s.reg 25#5 = BitVec.ofNat 64 (i+1)
  position : s.reg 26#5 = BitVec.ofNat 64 (written p.n i)

structure RoundStart (p : Plan c) (s : CPU) (i : Nat) : Prop extends Progress p s i where
  pc : s.pc = addr c.base 380
  previous : Holds s.mem p.data (Crypto.BlsXmd.previous p.seed p.suffix i)

structure BlockReady (p : Plan c) (s : CPU) (i : Nat) : Prop extends Progress p s i where
  pc : s.pc = addr c.base 420
  payload : Holds s.mem p.data (p.pre i)
  cursor : s.reg 6#5 = addr p.data (p.pre i).size

structure Hashed (p : Plan c) (s : CPU) (i : Nat) : Prop extends Progress p s i where
  pc : s.pc = addr c.base 454
  digest : Holds s.mem (addr p.work.base 40) (sha (p.pre i))

def HashLog (p : Plan c) (site : HashSite) (len : Nat) (events : Events) : Prop :=
  ∃ s t a, c.Call s t site a events ∧ s.pc = addr c.base site.start ∧
    Stable p (c.cpu s) ∧ a.size = len

def Plan.cost (_p : Plan c) (_site : HashSite) (len : Nat) := 9+callSteps len

theorem HashLog.bound (h : HashLog p site n events) : events.length ≤ p.cost site n := by
  obtain ⟨_,_,a,run,_,_,rfl⟩ := h
  obtain ⟨entry,log,_,hash,rfl⟩ := run.observed
  rw [List.length_append,hash.count]
  exact Nat.le_refl _

theorem HashLog.public {d : Context} {q : Plan d} (l : HashLog p site n events)
    (r : HashLog q site n trace) (image : c.image = d.image) (base : c.base = d.base)
    (sp : p.sp = q.sp) (work : p.work = q.work) : events = trace := by
  obtain ⟨s,t,a,x,pc,st,len⟩ := l
  obtain ⟨u,v,b,y,pc',st',len'⟩ := r
  obtain ⟨e,f,le,lh,rfl⟩ := x.observed
  obtain ⟨j,k,re,rh,rfl⟩ := y.observed
  obtain ⟨ll,ls,li,lo⟩ := entry_fields st site
  obtain ⟨rl,rs,ri,ro⟩ := entry_fields st' site
  rw [le,base] at ll
  rw [le,work] at li lo
  rw [le,sp] at ls
  rw [re] at rl rs ri ro
  have target : c.sha = d.sha := by rw [Context.sha,Context.sha,base,image]
  rw [target] at lh
  have body := lh.public rh (len.trans len'.symm) (ll.trans rl.symm) (ls.trans rs.symm)
    (li.trans ri.symm) (lo.trans ro.symm)
  have start : (c.cpu s).pc = (d.cpu u).pc := by change s.pc = u.pc;rw [pc,pc',base]
  simp only [HashSite.events,packetEvents,st.work,st'.work,Plan.buf,work,base,start,body]

#print axioms Plain.trans
#print axioms Frame.trans
#print axioms Plain.unchanged
#print axioms Plain.work
#print axioms Plain.out
#print axioms copy_plain
#print axioms call_frame
#print axioms HashLog.bound
#print axioms HashLog.public

end Crypto.BlsXmd.RISCV64
