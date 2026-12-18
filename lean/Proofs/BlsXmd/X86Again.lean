import Proofs.BlsXmd.X86MixData
import Proofs.BlsXmd.X86Finish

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

open Crypto.HMACSHA256.ARM64 (writeWords writeWords_byte)
open Crypto.HMACSHA256.X86_64 (rangeEvents_append)

def incRows (sp : Val) : Rows := [[rd sp,wr sp]]
def Plan.repeatLog (p : Plan c) :=
  record (addr c.base 522) increase (incRows p.sp) ++ p.mixLog ++ record (addr c.base 587) again [[]]

def incremented (s : Cpu) : Cpu :=
  let sp := s.regs.get .rsp
  let index := s.mem.readSize .q sp
  {s with mem := s.mem.writeSize .q sp (index + 1#64)
          flags := Flags.add .q index 1#64 s.flags
          rip := s.rip+5#64}

theorem inc_effect (live : s.ms = none) : X86.run increase s = incremented s ∧
    rangeEvents increase s = record s.rip increase (incRows (s.regs.get .rsp)) := by
  simp [increase,incremented,X86.run,addMI _ _ _ _ _ live,rangeEvents,record,localAccesses,
    dataAccesses,operandAccess,incRows,rd,wr,Ea.addr,Ea.offset,Size.bytes]

theorem Written.increment (h : Written p s i) (pc : s.rip = addr c.base 522) (ready : Loaded c s)
    (more : i+1 < rounds p.n) :
    Path c s (record (addr c.base 522) increase (incRows p.sp)) (incremented s) ∧
    Frame p s (incremented s) ∧ Progress p (incremented s) (i+1) ∧
    Holds (byteView (incremented s).mem) (addr p.work.base 40) (sha (p.pre i)) ∧
    (incremented s).rip = addr c.base 527 := by
  have r := p.slotRead (i := 0) (by decide)
  have w := p.slotWrite (i := 0) (by decide)
  simp [addr] at r w
  obtain ⟨run,seen⟩ := inc_effect h.live
  have path := ready.worker.recorded (checked_increase_522 c.image) pc
    (by rw [run];exact h.live) seen (by simp [incRows,h.stable.stack,r,w])
  rw [run,pc,h.stable.stack] at path
  have mem : (incremented s).mem = s.mem.writeSize .q (addr p.sp 0) (BitVec.ofNat 64 (i+1+1)) := by
    have eq := h.counters.counter
    simp [slotWord,addr] at eq
    simp [incremented,h.stable.stack,eq,addr,BitVec.ofNat_add]
  have store : Writes (byteView s.mem) (byteView (incremented s).mem) (addr p.sp 0) 8 := by
    rw [mem,byteView_write64];exact Writes.word _ _ _
  have away {r : Region} := store.apart (r := r) (w := p.save) p.saves (by change 0+8 ≤ 80;decide)
  have work := away (r := p.work) (fun q both => p.saveWork q both.symm)
  have out := away (r := p.uniform) (fun q both => p.saveOutput q both.symm)
  have bound := p.bound
  have size := hash_size (p.pre i)
  have g := h.stable
  refine ⟨path,Frame.slots store (by decide),⟨⟨g.stack,g.len,g.work,g.output,path.df.trans g.direction⟩,
    h.tag,h.live,h.material.same work,h.output.same out,more,⟨?_,?_⟩⟩,
    work.bytes p.window.valid h.digest (by omega),?_⟩
  · rw [slotWord,mem,read64_write64]
  · have old := h.counters.position
    rw [slotWord,byteView_read64] at old ⊢
    exact (store.word_away (k := 8) (by decide) (by decide) (by decide)).trans old
  · change s.rip+5#64 = _
    rw [pc,addr,BitVec.add_assoc];rfl

theorem jump_back (pc : s.rip = addr c.base 587) (live : s.ms = none) (loaded : Loaded c s) :
    Path c s (record (addr c.base 587) again [[]]) {s with rip := addr c.base 402} := by
  have dest : s.rip + 5#64 + (-190#64) = addr c.base 402 := by
    rw [pc,addr,BitVec.add_assoc,BitVec.add_assoc];rfl
  have run : X86.run again s = {s with rip := addr c.base 402} := by
    simp only [again,X86.run,List.foldl_cons,List.foldl_nil]
    rw [jump_run s (-190#64) 5 live (dest ▸ loaded.canonical (k := 402) (by decide))]
    exact congrArg (fun x => {s with rip := x}) dest
  have seen : rangeEvents again s = record s.rip again [[]] := rfl
  have path := loaded.worker.recorded (checked_again_587 c.image) pc
    (by rw [run];exact live) seen (by simp)
  rwa [pc,run] at path

attribute [local irreducible] mixed

theorem Written.resume (h : Written p s i) (pc : s.rip = p.nextPC i)
    (more : i+1 < rounds p.n) (loaded : Loaded c s) :
    ∃ t, Path c s p.repeatLog t ∧ Frame p s t ∧ RoundStart p t (i+1) := by
  rw [Plan.nextPC,if_pos more] at pc
  obtain ⟨inc,f,g,digest,pos⟩ := h.increment pc loaded more
  obtain ⟨path,stable,store⟩ := g.stable.mix g.live pos (loaded.keep inc)
  have m := mixed_effect g.live 4 (by decide)
  have pre := mix_data g.stable g.live g.material digest
  have earlier := inc.append path
  have top : (mixed (incremented s) 4).rip = addr c.base 587 := by
    rw [m.pc,pos,addr_add]
  have jump := jump_back top m.live (loaded.keep earlier)
  have cap := p.bound
  have fit : 368+32 ≤ p.work.bytes := by omega
  have counters := g.counters.store store fit
  have tag : Tagged p (mixed (incremented s) 4) := (m.regs .rbp (by decide)).trans g.tag
  refine ⟨_,earlier.append jump,f.trans ((Frame.work store fit).trans (Frame.unchanged rfl)),
    ⟨⟨stable.stack,stable.len,stable.work,stable.output,stable.direction⟩,tag,m.live,
      g.material.store store fit (by decide),g.output.store store fit,more,
      ⟨counters.counter,counters.position⟩⟩,rfl,pre⟩

#print axioms inc_effect
#print axioms Written.increment
#print axioms jump_back
#print axioms Written.resume

end Crypto.BlsXmd.X86_64
