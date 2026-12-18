import Proofs.BlsXmd.X86Suffix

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

theorem Stable.appendTag (g : Stable p s) (tag : Tagged p s) (live : s.ms = none) (seed : Bool)
    (pc : s.rip = addr c.base (suffixPC seed))
    (dest : s.regs.get .rdi = addr p.work.base (368+a.size))
    (data : Holds (byteView s.mem) p.data a)
    (suffix : Holds (byteView s.mem) (addr p.work.base 72) p.suffix)
    (fit : Fits p.work.bytes (a ++ p.suffix)) (loaded : Loaded c s) :
    ∃ t, Path c s (suffixLog p seed a.size) t ∧ Stable p t ∧ Tagged p t ∧
      Writes (byteView s.mem) (byteView t.mem) (addr p.work.base (368+a.size)) p.suffix.size ∧
      Packet c p.sp p.work t (suffixSite seed) (a ++ p.suffix) := by
  have cap := p.bound
  have sz := p.suffix_size
  have room : 368+a.size+p.suffix.size ≤ p.work.bytes := by
    have h := fit.extent
    change 344+(24+(a ++ p.suffix).size) ≤ p.work.bytes at h
    rw [ByteArray.size_append] at h
    omega
  have limit : p.work.base.toNat+p.work.bytes ≤ 2^64 := p.window.valid
  obtain ⟨init,rep,measure⟩ := suffix_checks c.image seed
  obtain ⟨run,seen⟩ := suffix_run live
  have first := loaded.worker.recorded init pc (by rw [run];exact live) seen (by simp)
  rw [pc,run] at first
  have next : (Crypto.BlsXmd.X86_64.forSuffix s).rip = addr c.base (suffixPC seed+7) := by
    change s.rip+7#64 = _
    rw [pc,addr,BitVec.add_assoc];cases seed <;> rfl
  have src : (Crypto.BlsXmd.X86_64.forSuffix s).regs.get .rsi = addr p.work.base 72 := by
    simp (config := {decide := true}) [Crypto.BlsXmd.X86_64.forSuffix,Regs.get_set_ne,g.work,Plan.buf,addr,BitVec.add_assoc]
  have dst : (Crypto.BlsXmd.X86_64.forSuffix s).regs.get .rdi = addr p.work.base (368+a.size) := by
    simp (config := {decide := true}) [Crypto.BlsXmd.X86_64.forSuffix,Regs.get_set_ne,dest]
  have count : (Crypto.BlsXmd.X86_64.forSuffix s).regs.get .rcx = BitVec.ofNat 64 p.suffix.size := by
    simp only [Crypto.BlsXmd.X86_64.forSuffix,Regs.get_set_same];exact tag
  obtain ⟨u,copy,result,store⟩ := copy_inside (loaded.keep first) rep (by cases seed <;> decide)
    next live g.forSuffix src dst count (by omega) room (by omega)
  have prev := first.append copy
  have pos : u.rip = addr c.base (suffixPC seed+9) := by
    rw [result.next,next,addr,BitVec.add_assoc];cases seed <;> rfl
  obtain ⟨tally,rows⟩ := count_run result.live
  have last := (loaded.worker.keep prev).recorded measure pos (by rw [tally];exact result.live) rows
    (by simp)
  rw [pos,tally] at last
  have stable := g.forSuffix.copy result
  have tagFirst : Tagged p (Crypto.BlsXmd.X86_64.forSuffix s) := by
    simpa (config := {decide := true}) [Tagged,Crypto.BlsXmd.X86_64.forSuffix,Regs.get_set_ne] using tag
  have tagEnd : Tagged p (withCount u) := by
    simpa (config := {decide := true}) [Tagged,withCount,Regs.get_set_ne] using tagFirst.copy result
  refine ⟨_,prev.append last,stable.counted,tagEnd,store,count_packet stable result.live fit ?_ ?_ ?_⟩
  · have keep := store.away (k := 368) data (by omega) (by omega) (by omega)
    apply Holds.append keep
    have old : Holds (byteView (Crypto.BlsXmd.X86_64.forSuffix s).mem) ((Crypto.BlsXmd.X86_64.forSuffix s).regs.get .rsi) p.suffix := by
      rw [src];exact suffix
    have h := result.data old
    rw [dst] at h
    rw [addr_add];exact h
  · rw [result.destination,dst,Plan.data,ByteArray.size_append,addr_add,addr,BitVec.add_assoc,
      ← BitVec.ofNat_add,Nat.add_assoc]
    rfl
  · rw [pos];cases seed <;> rfl

def Plan.indexLog (p : Plan c) := p.indexStart ++ suffixLog p false 33

theorem RoundStart.prepare (h : RoundStart p s i) (loaded : Loaded c s) :
    ∃ t, Path c s p.indexLog t ∧ Frame p s t ∧ Progress p t i ∧ Packet c p.sp p.work t .block (p.pre i) := by
  obtain ⟨first,f,g,pc,dest,data⟩ := h.index loaded
  have ptr : (indexed s).regs.get .rdi = addr p.work.base (368+(p.front i).size) := by
    rw [p.front_size];exact dest
  obtain ⟨out,last,stable,tag,store,args⟩ := g.stable.appendTag g.tag g.live false pc ptr data
    g.material.suffix (p.fits i) (loaded.keep first)
  rw [p.front_size] at last store
  have cap := p.bound
  have size := p.suffix_size
  have fit : 368+33+p.suffix.size ≤ p.work.bytes := by omega
  exact ⟨out,first.append last,f.trans (Frame.work store fit),
    ⟨stable,tag,args.live,g.material.store store fit (.inl (by decide)),g.output.store store fit,g.active,
      g.counters.store store fit⟩,args⟩

theorem RoundStart.hash (h : RoundStart p s i) (loaded : Loaded c s) :
    ∃ t log, Path c s (p.indexLog ++ log) t ∧ Frame p s t ∧
      HashLog p .block (33+p.suffix.size) log ∧ Hashed p t i := by
  obtain ⟨mid,first,f,g,args⟩ := h.prepare loaded
  obtain ⟨out,ev,path,run⟩ := args.execute p.window (loaded.keep first)
  exact ⟨_,_,first.append path,f.trans (Frame.hash run),⟨_,_,_,run,p.pre_size i⟩,
    ⟨g.stable.hash run path,g.tag.hash run,run.result.live,g.material.block run,g.output.hash run,
      g.active,g.counters.same (run.apart p.saveStack p.saveWork)⟩,run.pc,run.data⟩

#print axioms Stable.appendTag
#print axioms RoundStart.prepare
#print axioms RoundStart.hash

end Crypto.BlsXmd.X86_64
