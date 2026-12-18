import Proofs.BlsXmd.ARMPrepare

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 650000
namespace Crypto.BlsXmd.ARM64

open Arm64 (Reg Instr Memory)
open Crypto.ARM64.Imported

open Arm64 hiding State
local notation "CPU" => Arm64.State
open Crypto.HMACSHA256.ARM64 (programAt decodedEvents writeWords writeWords_canRead writeWords_canWrite
  writeWords_outside writeWords_byte read64_byte read64_eq_of_cells)

open Crypto.Baseline
open Crypto.BlsFp12Mul.ARM64 (view restore_linked_path view_scoped view_reg view_sp)
open EthLib.Cryptography.Hash.Sha256 renaming hash → sha

structure Called (sc : BorrowScope) (fast : Bool) (image : Image) (base : Address)
    (start out : CPU) (site : HashSite) (a : ByteArray)
    (events : List InstructionObservation) : Prop where
  result : HashPost sc fast (site.entry image base (view sc start)) (view sc out) a
  observed : ∃ entry trace, site.entry image base (view sc start) = view sc entry ∧
    HashRun sc (shaBase image base) entry a fast out trace ∧
    events = site.events image (view sc start) ++ trace

variable {α : Type} {text : α → Program} {worker child : α} {sc : BorrowScope} {fast : Bool}
  {s out t other : CPU} {image : Image} {base : Address} {site : HashSite}
  {w : Region} {a b : ByteArray} {events trace : List InstructionObservation}

theorem Prepared.invoke (h : Prepared sc fast image base (view sc s) site w a)
    (binding : text worker = programAt (routine image) base)
    (hash : text child = hashCode fast (shaBase image base))
    (loaded : (programAt (routine image) base).CodeLoaded (view sc s).mem)
    (code : (hashCode fast (shaBase image base)).CodeLoaded (view sc s).mem)
    (real : (hashCode fast (shaBase image base)).CodeLoaded s.mem) :
    ∃ out events, Path text sc fast (shaBase image base) s events out ∧
      Called sc fast image base s out site a events := by
  have setup := linked_hash_call binding h.pc loaded h.live h.header
  have access := setup.borrowed_accesses (view_scoped sc s.mem)
  obtain ⟨before,lifted,projected,frame⟩ := restore_linked_path setup s rfl
  have ready := h.entry code loaded
  rw [projected] at ready
  obtain ⟨after,log,path,call,post⟩ := hash_invoke hash ready (lifted.keeps_code real)
  rw [← projected] at post
  exact ⟨after,_,.append (.localRun lifted access frame) path,post,before,log,projected,call,rfl⟩

theorem real_regs {entry : CPU}
    (eq : site.entry image base (view sc s) = view sc entry) :
    entry.sp = s.sp ∧ entry.readReg64 .x0 = s.readReg64 .x22 + 336 ∧
    entry.readReg64 .x1 = s.readReg64 .x22 + site.result.zeroExtend 64 ∧
    entry.readReg64 .lr = addr base (site.atPC+4) := by
  have regs := site_regs site image base (view sc s)
  rw [eq] at regs
  exact regs

theorem Called.bound (run : Called sc fast image base s out site a events) (small : a.size < 2^61) :
    events.length ≤ callCost image base s.sp (s.readReg64 .x22) site a.size fast := by
  obtain ⟨entry,log,eq,hash,rfl⟩ := run.observed
  obtain ⟨stack,input,output,lr⟩ := real_regs eq
  have h := hash.bound small
  rw [stack,input,output,lr] at h
  rw [List.length_append,site_count,callCost]
  exact Nat.add_le_add_left h 8

theorem site_observation (s : CPU) (off : Address) :
    instructionObservation (.bl off) s = ⟨s.pc,s.pc+off,s.sp,s.sp,[]⟩ := by rfl

theorem site_public (site : HashSite) (image : Image) (s t : CPU)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) (work : s.readReg64 .x22 = t.readReg64 .x22) :
    site.events image s = site.events image t := by
  have step (u : CPU) : (packetState site u).pc = u.pc+28 ∧
      (packetState site u).sp = u.sp := ⟨rfl,rfl⟩
  simp only [HashSite.events,HashSite.call,packetEvents,site_observation,
    (step s).1,(step s).2,(step t).1,(step t).2,pc,sp,work]

theorem Called.public {otherScope : BorrowScope}
    (left : Called sc fast image base s out site a events)
    (right : Called otherScope fast image base t other site b trace)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) (work : s.readReg64 .x22 = t.readReg64 .x22)
    (len : a.size = b.size) : events = trace := by
  obtain ⟨_,_,l,lh,rfl⟩ := left.observed
  obtain ⟨_,_,r,rh,rfl⟩ := right.observed
  obtain ⟨ls,li,lo,ll⟩ := real_regs l
  obtain ⟨rs,ri,ro,rl⟩ := real_regs r
  rw [site_public site image (view sc s) (view otherScope t) pc sp work,
    lh.public rh len (ls.trans (sp.trans rs.symm)) (by rw [li,ri,work]) (by rw [lo,ro,work])
      (ll.trans rl.symm)]

theorem Called.returned (run : Called sc fast image base s out site a events) :
    out.pc = addr base (site.atPC+4) ∧ out.sp = s.sp ∧ out.status = .Running ∧
    Holds (view sc out).mem (s.readReg64 .x22+site.result.zeroExtend 64) (sha a) ∧
    Access sc (view sc out).mem := by
  obtain ⟨sp,_,dst,lr⟩ := site_regs site image base (view sc s)
  have ret := run.result
  have digest := ret.digest
  rw [dst] at digest
  exact ⟨ret.pc.trans lr,ret.abi.stack.trans sp,ret.live,digest,ret.read,ret.write⟩

#print axioms Prepared.invoke
#print axioms real_regs
#print axioms Called.bound
#print axioms site_observation
#print axioms site_public
#print axioms Called.public
#print axioms Called.returned

end Crypto.BlsXmd.ARM64
