import Proofs.BlsXmd.RISCVReady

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


variable {bytes : List (Array UInt8)} {base : Addr} {s t u : CPU} {ops : List Op}
  {events trace : Events} {off i n : Nat} {dst : Bool}

open Crypto.RISCV64 (CallerEntry CallResult FrameResult ImageExecution PermittedPath callCode
  callSteps call_instruction_count callerInput callerOutput callerStack callerImage callBorrow
  BorrowAgreement MemorySchedule memoryEvent accessTrace SamePublicCall)
open Crypto.HMACSHA256.RISCV64 (ShaCode ShaResources establish_sha_entry shaInstructionEvents
  sha_instruction_events_public sha_events_flatten ScopedPermissions)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.Baseline (Region BorrowScope CallAccess)
open Crypto.RISCV64.SailPort
open EthLib.Cryptography.Hash.Sha256 renaming hash → sha

variable {sc : BorrowScope} {a b : ByteArray}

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


variable {c : Context} {w : Region} {sp : Addr} {site : HashSite}

def HashSite.outOff : HashSite → Nat
  | .dst => 72
  | .seed => 8
  | .block => 40

theorem out_position (site : HashSite) : site.outOff % 8 = 0 ∧ site.outOff+32 ≤ 344 := by
  cases site <;> decide

structure Window (c : Context) (sp : Addr) (work : Region) : Prop where
  aligned : work.base.toNat % 8 = 0
  valid : work.Valid
  available : 480 ≤ sp.toNat
  stack : sp.toNat % 16 = 0
  workRAM : RAMWindow work.base work.bytes
  codeRAM : RAMWindow c.sha Crypto.RISCV64.image.size
  stackRAM : RAMWindow (sp-480) 480
  workStack : work.Disjoint (stackRegion sp 480)
  workCode : work.Disjoint (callerImage c.sha)
  stackCode : (stackRegion sp 480).Disjoint (callerImage c.sha)
  textHeld : ∀ p, (callerImage c.sha).Contains p → c.sc.shared p
  workHeld : ∀ p, work.Contains p → c.sc.exclusive p
  stackHeld : ∀ p, (stackRegion sp 480).Contains p → c.sc.exclusive p

structure Prepared (c : Context) (sp : Addr) (w : Region) (s : CPU) (site : HashSite)
    (a : ByteArray) : Prop where
  fit : Fits w.bytes a
  stack : s.reg 2 = sp
  input : s.reg 10 = addr w.base 344
  output : s.reg 11 = addr w.base site.outOff
  encoded : EncodedByteList (c.cpu s).mem (s.reg 10) (packet a)
  pc : s.pc = c.sha
  link : (s.reg 1).toNat % 2 = 0
  rights : Rights c.sc (c.cpu s).mem

theorem Prepared.resources (p : Prepared c sp w s site a) (win : Window c sp w)
    (code : ReadyCode c s) :
    ShaResources c.sha s (packet a).size ∧ HashScope c.sc c.sha s a ∧
      CallerPlacement c.sha s (packet a).size := by
  have input : callerInput s (packet a).size = regionSlice w 344 (packet a).size := by
    unfold callerInput;erw [p.input];rfl
  have output : callerOutput s = regionSlice w site.outOff 32 := by
    unfold callerOutput;erw [p.output];rfl
  have frame : callerStack s = stackRegion sp 480 := by
    unfold callerStack entryStack;erw [p.stack];rfl
  have size := p.fit.extent
  obtain ⟨align,bound⟩ := out_position site
  have space : site.outOff+32 ≤ w.bytes := by omega
  have inputIn := regionSlice_inside _ _ _ win.valid size
  have outputIn := regionSlice_inside _ _ _ win.valid space
  have ownsIn (q : Addr) (h : (callerInput s (packet a).size).Contains q) : c.sc.exclusive q :=
    win.workHeld q (inputIn q (input ▸ h))
  have ownsOut (q : Addr) (h : (callerOutput s).Contains q) : c.sc.exclusive q :=
    win.workHeld q (outputIn q (output ▸ h))
  have ownsStack (q : Addr) (h : (callerStack s).Contains q) : c.sc.exclusive q :=
    win.stackHeld q (frame ▸ h)
  have rights := rights_real p.rights
  refine ⟨⟨?_,?_,p.stack ▸ win.stack,p.stack ▸ win.available,?_,?_,?_,?_,?_,?_,?_,
    fun q h => rights.read q (.inr (ownsIn q h)),fun q h => rights.write q (ownsOut q h),
    fun q h => rights.read q (.inr (ownsStack q h)),fun q h => rights.write q (ownsStack q h)⟩,
    ⟨?_,fun q h => h.elim (ownsStack q) (ownsOut q)⟩,⟨?_,?_,?_,win.codeRAM,code.execute⟩⟩
  · erw [p.input];exact addr_aligned _ _ win.aligned (by decide)
  · erw [p.output];exact addr_aligned _ _ win.aligned align
  · rw [input];exact regionSlice_valid _ _ _ win.valid size
  · rw [output];exact regionSlice_valid _ _ _ win.valid space
  · rw [input,output];exact regionSlices_disjoint _ _ _ _ _ win.valid bound size
  · rw [output,frame];exact fun q h => win.workStack q ⟨outputIn q h.1,h.2⟩
  · rw [output];exact fun q h => win.workCode q ⟨outputIn q h.1,h.2⟩
  · rw [frame,input];exact fun q h => win.workStack q ⟨inputIn q h.2,h.1⟩
  · rw [frame];exact win.stackCode
  · intro q h
    rcases h with (x|x)|(x|x)
    · exact .inr (ownsIn q x)
    · exact .inl (win.textHeld q x)
    · exact .inr (ownsStack q x)
    · exact .inr (ownsOut q x)
  · erw [p.input];exact win.workRAM.offset size (by change 0 < 24+_;omega)
  · erw [p.output];exact win.workRAM.offset space (by decide)
  · unfold entryStack;erw [p.stack];exact win.stackRAM

theorem Prepared.invoke (p : Prepared c sp w s site a) (win : Window c sp w)
    (code : ReadyCode c s) :
    ∃ t events, Path c s events t ∧ HashRun c.sha s a events t := by
  obtain ⟨res,scope,place⟩ := p.resources win code
  have enc := p.encoded
  have real : EncodedByteList s.mem (s.reg 10) (packet a) :=
    ⟨(restricted_read64 _ _ _).symm.trans enc.size,
      (restricted_read64 _ _ _).symm.trans enc.offset,
      (restricted_read64 _ _ _).symm.trans enc.count,
      fun j => (restricted_read8 _ _ _).symm.trans (enc.bytes j)⟩
  obtain ⟨out,log,run⟩ := hash_run real p.fit.bounded res code.hash p.pc p.link
  exact ⟨out,log,.hash run scope place,run⟩

#print axioms out_position
#print axioms Prepared.resources
#print axioms Prepared.invoke

end Crypto.BlsXmd.RISCV64
