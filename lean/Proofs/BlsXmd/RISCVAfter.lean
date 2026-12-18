import Proofs.BlsXmd.RISCVInvoke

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

open Crypto.BlsXmd.ARM64 (read_slice)
open Crypto.RISCV64 (savedRegisters untouchedABIRegs)

def kept : List Reg := [2,3,4,8,9,18,19,20,21,22,23,24,25,26,27]

theorem preserved {base : Addr} (r : Reg) (hr : r ∈ kept) (h : HashRun base s a events t) :
    t.reg r = s.reg r := by
  have v := h.result.restored
  have z := h.result.untouched
  simp only [kept,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h.result.sp
  · exact z _ (by decide)
  · exact z _ (by decide)
  · exact congrArg (fun x : Vector Addr 8 => x[0]) v
  · exact congrArg (fun x : Vector Addr 8 => x[1]) v
  · exact congrArg (fun x : Vector Addr 8 => x[2]) v
  · exact congrArg (fun x : Vector Addr 8 => x[3]) v
  · exact congrArg (fun x : Vector Addr 8 => x[4]) v
  · exact congrArg (fun x : Vector Addr 8 => x[5]) v
  · exact congrArg (fun x : Vector Addr 8 => x[6]) v
  · exact congrArg (fun x : Vector Addr 8 => x[7]) v
  all_goals exact z _ (by decide)

theorem entry_register (site : HashSite) (c : Context) (s : CPU) (r : Reg) (hr : r ∈ kept) :
    (site.entry c s).reg r = s.reg r := by
  have safe : ∀ r : Reg, r ∈ kept → r ≠ 0 ∧ r ≠ 1 ∧ r ≠ 10 ∧ r ≠ 11 ∧ r ≠ 29 ∧ r ≠ 30 := by
    decide +kernel
  obtain ⟨a,b,d,e,f,g⟩ := safe r hr
  change (((((s.put 29 (site.count s)).put 10 (s.reg 20#5+336)).put 30 (site.count s+24)).put
    30 24).put 11 (s.reg 20#5+site.dest) |>.put 1 (site.link c.base)).reg r = _
  simp only [reg_put,a,b,d,e,f,g,if_false]

variable {out : CPU}

theorem kept_reg (run : c.Call s out site a events) (r : Reg) (hr : r ∈ kept) :
    (c.cpu out).reg r = (c.cpu s).reg r := by
  obtain ⟨entry,_,eq,hash,_⟩ := run.observed
  have k := entry_register site c (c.cpu s) r hr
  rw [eq] at k
  exact (preserved r hr hash).trans k

theorem Stable.returned (h : Stable p (c.cpu s)) (run : c.Call s out site a events) :
    Stable p (c.cpu out) := by
  have reg := kept_reg run
  refine ⟨(reg 2 (by decide)).trans h.stack,(reg 19 (by decide)).trans h.len,
    (reg 20 (by decide)).trans h.work,(reg 21 (by decide)).trans h.output,
    (reg 24 (by decide)).trans h.data,?_⟩
  obtain ⟨entry,_,eq,hash,_⟩ := run.observed
  have r := h.rights.keep (call_header h site)
  rw [eq] at r
  exact rights_view ((retained_hash hash.path).keep (rights_real r))

theorem Called.returned (run : c.Call s out site a events) (h : Stable p (c.cpu s)) :
    (c.cpu out).pc = site.link c.base ∧
    Holds (c.cpu out).mem (addr p.work.base site.outOff) (sha a) := by
  obtain ⟨entry,_,eq,hash,_⟩ := run.observed
  obtain ⟨link,_,_,dst⟩ := entry_fields h site
  rw [eq] at link dst
  refine ⟨hash.result.pc.trans link,?_⟩
  have data := hash.digest
  rw [show entry.reg 11 = _ from dst] at data
  exact fun i => (restricted_read8 _ _ _).trans (data i)

theorem hash_away (h : Stable p (c.cpu s)) (run : c.Call s out site a events)
    (r : Region) (stack : r.Disjoint (stackRegion p.sp 480))
    (digest : r.Disjoint (regionSlice p.work site.outOff 32)) :
    Same (site.entry c (c.cpu s)).mem (c.cpu out).mem r := by
  obtain ⟨entry,_,eq,hash,_⟩ := run.observed
  obtain ⟨_,sp,_,dst⟩ := entry_fields h site
  rw [eq] at sp dst ⊢
  have st : callerStack entry = stackRegion p.sp 480 := by
    unfold callerStack entryStack;erw [show entry.reg 2 = _ from sp];rfl
  have toDest : callerOutput entry = regionSlice p.work site.outOff 32 := by
    unfold callerOutput;erw [show entry.reg 11 = _ from dst];rfl
  intro q hit
  have same := hash.frame q (fun g => stack q ⟨hit,st ▸ g⟩) (fun g => digest q ⟨hit,toDest ▸ g⟩)
  exact congrArg (Option.map fun (perm,byte) =>
    (Crypto.BlsFp6Mul.RISCV64.restrictPerm c.sc q perm,byte)) same

theorem call_away (h : Stable p (c.cpu s)) (run : c.Call s out site a events)
    (r : Region) (stack : r.Disjoint (stackRegion p.sp 480)) (work : r.Disjoint p.work) :
    Same (c.cpu s).mem (c.cpu out).mem r := by
  have cap := p.bound
  have bound := (out_position site).2
  have sub := regionSlice_inside p.work site.outOff 32 p.window.valid (by omega)
  exact ((call_header h site).apart p.window.valid (by omega) work).trans
    (hash_away h run r stack (fun q g => work q ⟨g.1,sub q g.2⟩))

theorem Published.hash (prev : Published p (c.cpu s).mem i) (h : Stable p (c.cpu s))
    (run : c.Call s out site a events) : Published p (c.cpu out).mem i :=
  prev.same (call_away h run p.uniform p.outputStack p.separate)

theorem call_slice (h : Stable p (c.cpu s)) (run : c.Call s out site a events)
    (off len : Nat) (fits : off+len ≤ 344)
    (away : off+len ≤ site.outOff ∨ site.outOff+32 ≤ off) :
    Same (c.cpu s).mem (c.cpu out).mem (regionSlice p.work off len) := by
  have cap := p.bound
  have valid := p.window.valid
  have sub := regionSlice_inside p.work off len valid (by omega)
  have bound := (out_position site).2
  have head := (call_header h site).within valid (by omega)
    (regionSlices_disjoint p.work off len 344 24 valid fits (by omega))
  refine head.trans (hash_away h run _ (fun q g => p.window.workStack q ⟨sub q g.1,g.2⟩) ?_)
  cases away with
  | inl h => exact regionSlices_disjoint _ _ _ _ _ valid h (by omega)
  | inr h =>
    have d := regionSlices_disjoint p.work site.outOff 32 off len valid h (by omega)
    exact fun q g => d q g.symm

theorem Material.block (prev : Material p (c.cpu s).mem) (h : Stable p (c.cpu s))
    (run : c.Call s out .block a events) : Material p (c.cpu out).mem := by
  have cap := p.bound
  have sz := p.seed_size
  have sf := p.suffix_size
  have keep := call_slice h run
  simp only [HashSite.outOff] at keep
  have valid := p.window.valid
  exact ⟨prev.seed.slice valid (by omega) (keep _ _ (by omega) (by omega)),
    prev.suffix.slice valid (by omega) (keep _ _ (by omega) (by omega)),
    (read_slice (i := 336) valid (by omega) (keep _ _ (by omega) (by omega))).trans prev.count⟩

#print axioms preserved
#print axioms entry_register
#print axioms kept_reg
#print axioms Stable.returned
#print axioms Called.returned
#print axioms hash_away
#print axioms call_away
#print axioms Published.hash
#print axioms call_slice
#print axioms Material.block

end Crypto.BlsXmd.RISCV64
