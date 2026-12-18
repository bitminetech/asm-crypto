import Proofs.BlsXmd.X86Input
import X86.Effects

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

open Crypto.BlsXmd.ARM64 (transfer transfer_data zeroBlock withLength length_size triple_frame triple_data trunc_nat)

open Crypto.Reference (ByteList)

variable {msg : Input p p.msg}

def clear (s : Cpu) : Cpu :=
  {s with
    regs := s.regs.set .rax 0#64
    rip := s.rip + 2#64
    flags := Flags.logic .d 0#64 (s.oracle.bits s.oracle.cursor) s.flags
    oracle := {s.oracle with cursor := s.oracle.cursor + 1}}

theorem clear_effect (s : Cpu) (live : s.ms = none) :
    X86.step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s = clear s := by
  rw [step_xor_reg_reg _ _ _ live]
  simp [clear,Value.trunc,Value.writeView,Size.mask]

def forPad (s : Cpu) : Cpu :=
  clear {s with regs := s.regs.set .rcx (s.regs.get .r13+360#64),rip := s.rip+7#64}

theorem pad_run (live : s.ms = none) : X86.run zeroArgs s = forPad s ∧
    rangeEvents zeroArgs s = record s.rip zeroArgs [[],[]] := by
  simp (disch := exact live) only [zeroArgs,X86.run,List.foldl_cons,List.foldl_nil,
    record,rangeEvents,lea_q,clear_effect]
  simp [forPad,localAccesses,dataAccesses,operandAccess]

def Plan.padLog (p : Plan c) := record (addr c.base 160) zeroArgs [[],[]] ++ p.fillEvents false 8

theorem Sealed.pad (r : Sealed p msg s) (ready : Loaded c s) :
    ∃ t, Path c s p.padLog t ∧ Frame p s t ∧ Padded p msg t := by
  obtain ⟨run,seen⟩ := pad_run r.live
  have first := ready.worker.recorded (checked_zeroArgs_160 c.image) r.pc
    (by rw [run];exact r.live) seen (by simp)
  rw [run,r.pc] at first
  have g := r.stable
  have h : Stable p (forPad s) := by
    refine ⟨?_,?_,?_,?_,first.df.trans g.direction⟩
    all_goals simp (config := {decide := true}) [forPad,clear,Regs.get_set_ne,g.stack,g.len,g.output,g.work]
  have tag : Tagged p (forPad s) := by
    simpa (config := {decide := true}) [Tagged,forPad,clear,Regs.get_set_ne] using r.tag
  have beginFill : Filled p (forPad s) (forPad s) false 0 := by
    refine ⟨r.live,?_,?_,by simp,fun _ => rfl,fun _ _ _ _ => rfl,rfl⟩
    · change s.rip+7#64+2#64 = _
      rw [r.pc,addr,BitVec.add_assoc,BitVec.add_assoc];rfl
    · simp (config := {decide := true}) [forPad,clear,Regs.get_set_ne,g.work,Plan.src,addr]
      exact p.buf_data
  obtain ⟨t,path,f⟩ := beginFill.execute (ready.keep first)
  obtain ⟨stable,tagged⟩ := f.keep h tag path
  have w : Writes (byteView s.mem) (byteView t.mem) (addr p.work.base 368) 64 := f.writes
  have cap := p.bound
  have fit : 368+64 ≤ p.work.bytes := by omega
  refine ⟨_,first.append path,Frame.work w fit,r.toWithTag.store stable tagged f.live w (by decide) fit,
    f.pc,?_,r.message.store w fit,?_,f.padding⟩
  · rw [f.regs _ (by decide) (by decide) (by decide)]
    simp (config := {decide := true}) [forPad,clear,Regs.get_set_ne,r.register]
  · rw [f.src]
    change addr (addr p.work.base 368) 64 = _
    rw [addr_add]

#print axioms clear_effect
#print axioms pad_run
#print axioms Sealed.pad

end Crypto.BlsXmd.X86_64
