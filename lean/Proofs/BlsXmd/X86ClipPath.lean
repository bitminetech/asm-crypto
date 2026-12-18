import Proofs.BlsXmd.X86Clip

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
namespace Crypto.BlsXmd.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event DataByte platformState)
open Crypto.X86_64.Linked (Family LinkedReplay CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded fetch_loaded)
open Crypto.HMACSHA256.X86_64 (localAccesses PermittedAccesses copyByte rangeEvents)
open Crypto.Keccak256 (byteLength)

open Crypto.X86_64 (NativeSerial SameContext byteView ReportedAccess ScheduledExecution)
open Crypto.X86_64.SHA (stablePlatform)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.HMACSHA256.X86_64 (authorized_event ScopedAuthority)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)


variable {c d : Context} {s t u v : Cpu} {ev trace : List Event} {a b : ByteArray}

variable {off : Nat} {ops : List Instr} {j : Bool}

open Crypto.HMACSHA256 (stackRegion stackRegion_valid regionSlice regionSlice_valid
  regionSlice_inside regionSlices_disjoint EncodedByteList)
open Crypto.BlsXmd.ARM64 (addr addr_add addr_aligned)
open Crypto.X86_64 (byteView_read byteView_read64)

variable {w : Region} {sp : Val} {site : HashSite}

open Crypto.BlsXmd.ARM64 (Holds Writes)
open Crypto.HMACSHA256.X86_64 (store64_outside)
open EthLib.Cryptography.Hash.Sha256 renaming hash → sha

open Crypto.Kzg.Challenge.X86_64 (move_q lea_q store_imm_q store_reg_q move_imm_d)
open Crypto.X86_64 (dataAccesses operandAccess byteView_write64 byteView_write)
open Crypto.BlsXmd.ARM64 (headerMem encoded_packet header_frame)

open Crypto.BlsXmd.ARM64 (Same part_mem part_byte)

open Crypto.BlsXmd.ARM64 (read_slice addr_ne)
open Crypto.HMACSHA256.X86_64 (copyEvents copySteps)

variable {p : Plan c} {q : Plan d} {i k n : Nat}

open Crypto.X86_64 (read64_write64)

def Plan.clipLog (p : Plan c) :=
  record (addr c.base 476) remaining (measureRows p.sp) ++
    [(addr c.base 492,selectCount,[])] ++
    record (addr c.base 496) outputArgs (publishRows p.sp)

theorem Hashed.clipPath (h : Hashed p s i) (ready : Loaded c s) :
    Path c s p.clipLog (clipped s) := by
  have r : Granted c.auth (rd (p.sp+8#64)) := p.slotRead (i := 8) (by decide)
  have w : Granted c.auth (wr (p.sp+8#64)) := p.slotWrite (i := 8) (by decide)
  have front := ready.worker.recorded (checked_remaining_476 c.image) h.pc
    (by rw [sized_run h.live];exact h.live) (sized_events h.live)
    (by simp [measureRows,h.stable.stack,r])
  rw [sized_run h.live,h.pc,h.stable.stack] at front
  have mid := ready.worker.keep front
  have pc : (sized s).rip = addr c.base 492 := by
    change s.rip + 16#64 = _
    rw [h.pc,addr,BitVec.add_assoc];rfl
  have code := checked_selectCount_492 c.image
  have allowed : PermittedAccesses c.auth (sized s) selectCount [] :=
    ⟨fetch_grant mid.text code pc,by simp⟩
  have choose := fetched_step code pc (by decide) mid.code h.live .select rfl allowed
  rw [pc,select_effect h.live] at choose
  have left := front.append (.scalar mid choose)
  have pc' : (selected s).rip = addr c.base 496 := by
    change s.rip + 20#64 = _
    rw [h.pc,addr,BitVec.add_assoc];rfl
  have sp' : (selected s).regs.get .rsp = p.sp := by
    simp (config := {decide := true}) [selected,sized,Regs.get_set_ne,h.stable.stack]
  have last := (ready.worker.keep left).recorded (checked_outputArgs_496 c.image) pc'
    (by rw [clipped_run h.live];exact h.live) (clipped_events (s := selected s) h.live)
    (by simp [publishRows,sp',r,w])
  rw [clipped_run h.live,pc',sp'] at last
  exact left.append last

theorem Hashed.clipMemory (h : Hashed p s i) :
    (clipped s).mem = s.mem.writeSize .q (addr p.sp 8) (BitVec.ofNat 64 (written p.n (i+1))) := by
  change s.mem.writeSize .q (s.regs.get .rsp + 8#64) (used s + portion s) = _
  rw [h.stable.stack,h.usedEq,h.amountEq,← BitVec.ofNat_add,copy_count]
  rfl

structure OutputReady (p : Plan c) (s : Cpu) (i : Nat) : Prop where
  stable : Stable p s
  tag : Tagged p s
  live : s.ms = none
  material : Material p (byteView s.mem)
  output : Published p (byteView s.mem) i
  active : i < rounds p.n
  counters : Counters p s i (i+1)
  pc : s.rip = addr c.base 513
  digest : Holds (byteView s.mem) (addr p.work.base 40) (sha (p.pre i))
  src : s.regs.get .rsi = addr p.work.base 40
  dest : s.regs.get .rdi = addr p.uniform.base (24+written p.n i)
  amount : s.regs.get .rcx = BitVec.ofNat 64 (Crypto.BlsXmd.amount p.n i)

theorem Hashed.clip (h : Hashed p s i) (ready : Loaded c s) :
    Path c s p.clipLog (clipped s) ∧ Frame p s (clipped s) ∧ OutputReady p (clipped s) i := by
  have path := h.clipPath ready
  have store : Writes (byteView s.mem) (byteView (clipped s).mem) (addr p.sp 8) 8 := by
    rw [h.clipMemory,byteView_write64];exact Writes.word _ _ _
  have work := store.apart (w := p.save) p.saves (by change 8+8 ≤ 80;decide)
    (r := p.work) (fun q both => p.saveWork q both.symm)
  have out := store.apart (w := p.save) p.saves (by change 8+8 ≤ 80;decide)
    (r := p.uniform) (fun q both => p.saveOutput q both.symm)
  have bound := p.bound
  have size := hash_size (p.pre i)
  have stable := h.stable
  refine ⟨path,Frame.slots store (by decide),⟨?_,?_,?_,?_,path.df.trans stable.direction⟩,
    ?_,h.live,h.material.same work,h.output.same out,h.active,⟨?_,?_⟩,?_,
    work.bytes p.window.valid h.digest (by omega),?_,?_,?_⟩
  · simp (config := {decide := true}) [clipped,selected,sized,Regs.get_set_ne,stable.stack]
  · simp (config := {decide := true}) [clipped,selected,sized,Regs.get_set_ne,stable.len]
  · simp (config := {decide := true}) [clipped,selected,sized,Regs.get_set_ne,stable.work]
  · simp (config := {decide := true}) [clipped,selected,sized,Regs.get_set_ne,stable.output]
  · simpa (config := {decide := true}) [Tagged,clipped,selected,sized,Regs.get_set_ne] using h.tag
  · have old := h.counters.counter
    rw [slotWord,byteView_read64] at old ⊢
    exact (store.word_away (k := 0) (by decide) (by decide) (by decide)).trans old
  · rw [slotWord,h.clipMemory,read64_write64]
  · change s.rip + 37#64 = _
    rw [h.pc,addr,BitVec.add_assoc];rfl
  · simp [clipped,stable.work,Plan.buf,addr,BitVec.add_assoc]
  · simp (config := {decide := true}) [clipped,Regs.get_set_ne,h.usedEq,stable.output,Plan.out,addr,BitVec.ofNat_add]
    rw [BitVec.add_comm,BitVec.add_assoc]
  · simp (config := {decide := true}) [clipped,selected,Regs.get_set_ne,h.amountEq]

#print axioms Hashed.clipPath
#print axioms Hashed.clipMemory
#print axioms Hashed.clip

end Crypto.BlsXmd.X86_64
