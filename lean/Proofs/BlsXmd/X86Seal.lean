import Proofs.BlsXmd.X86Input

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

open Crypto.BlsXmd.ARM64 (append_byte)
open EthLib.Cryptography.Bls.HashToCurve (oversizeDstPrefix)
variable {msg : Input p p.msg} {dst : Input p p.dst}

structure Intro (p : Plan c) (msg : Input p p.msg) (s : Cpu) : Prop where
  stable : Stable p s
  live : s.ms = none
  output : Published p (byteView s.mem) 0
  register : s.regs.get .rbx = msg.region.base
  message : msg.Encoded s

structure TagReady (p : Plan c) (msg : Input p p.msg) (s : Cpu) : Prop extends Intro p msg s where
  pc : s.rip = addr c.base 148
  size : s.regs.get .r8 = BitVec.ofNat 64 (tag p.dst).size
  data : Holds (byteView s.mem) (addr p.work.base 72) (tag p.dst)

def Plan.tagPC (p : Plan c) :=
  if p.dst.size ≤ 255 then addr c.base 136 else addr c.base 60

structure TagStart (p : Plan c) (msg : Input p p.msg) (dst : Input p p.dst)
    (s : Cpu) : Prop extends Intro p msg s where
  pc : s.rip = p.tagPC
  src : s.regs.get .r15 = dst.ptr
  size : s.regs.get .r8 = BitVec.ofNat 64 p.dst.size
  data : dst.Encoded s

theorem Intro.store (h : Intro p msg s) (stable : Stable p t) (live : t.ms = none)
    (reg : t.regs.get .rbx = s.regs.get .rbx)
    (w : Writes (byteView s.mem) (byteView t.mem) (addr p.work.base i) n) (fit : i+n ≤ p.work.bytes) :
    Intro p msg t :=
  ⟨stable,live,h.output.store w fit,reg.trans h.register,h.message.store w fit⟩

theorem Intro.hash (h : Intro p msg s) (run : Called c p.sp p.work s t site a ev)
    (path : Path c s ev t) : Intro p msg t :=
  ⟨h.stable.hash run path,run.result.live,h.output.hash run,(run.kept 0).trans h.register,
    h.message.hash run⟩

def tagEnd (s : Cpu) := s.regs.get .r13 + s.regs.get .r8 + 64#64

def sealState (s : Cpu) : Cpu :=
  let n := s.regs.get .r8
  {s with regs := (s.regs.set .r8 (n+1#64)).set .rbp (n+1#64)
          flags := Flags.add .q n 1#64 s.flags
          mem := s.mem.write (tagEnd s) (n.truncate 8)
          rip := s.rip+12#64}

theorem store_tag (s : Cpu) (live : s.ms = none) :
    X86.step ⟨.mov .b (.mem {base := some .r13,index := some .r8,disp := 64#64}) (.reg .r8),5⟩ s =
      {s with mem := s.mem.write (tagEnd s) ((s.regs.get .r8).truncate 8)
              rip := s.rip+5#64} := by
  simp [X86.step,Cpu.stopped,live,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.getReg,Cpu.writeOperand,
    Ea.addr,Ea.offset,Scale.toVal,tagEnd,Cpu.writeMem,Cpu.setRip,Mem.writeSize,Mem.writeN,Size.bytes,
    Value.trunc,Size.mask]
  exact congrArg (s.mem.write _) (BitVec.and_allOnes (x := (s.regs.get .r8).setWidth 8))

def sealRows (endAt : Val) : Rows := [[wb endAt],[],[]]

theorem seal_run (live : s.ms = none) : X86.run sealTag s = sealState s ∧
    rangeEvents sealTag s = record s.rip sealTag (sealRows (tagEnd s)) := by
  simp (disch := exact live) only [sealTag,X86.run,List.foldl_cons,List.foldl_nil,rangeEvents,
    record,sealRows,store_tag,addRI,move_q]
  simp [sealState,tagEnd,BitVec.add_assoc,wb,localAccesses,dataAccesses,operandAccess,
    Ea.addr,Ea.offset,Scale.toVal,Size.bytes]

def Plan.sealLog (p : Plan c) :=
  record (addr c.base 148) sealTag (sealRows (addr p.work.base (72+(tag p.dst).size)))

theorem TagReady.seal (r : TagReady p msg s) (loaded : Loaded c s) :
    Path c s p.sealLog (sealState s) ∧ Frame p s (sealState s) ∧ Sealed p msg (sealState s) := by
  have g := r.stable
  have cap := p.bound
  have len := tag_length p.dst
  have atEnd : tagEnd s = addr p.work.base (72+(tag p.dst).size) := by
    rw [tagEnd,BitVec.add_assoc,BitVec.add_comm (s.regs.get .r8),← BitVec.add_assoc,g.work,
      Plan.buf,addr,BitVec.add_assoc,r.size,addr,BitVec.ofNat_add,BitVec.add_assoc,← BitVec.add_assoc 8#64]
    rfl
  have fit : 72+(tag p.dst).size+1 ≤ p.work.bytes := by omega
  obtain ⟨run,seen⟩ := seal_run r.live
  have path := loaded.worker.recorded (checked_sealTag_148 c.image) r.pc
    (by rw [run];exact r.live) seen (by simp [sealRows,atEnd,p.window.writeByte fit])
  rw [r.pc,atEnd,run] at path
  have mem : byteView (sealState s).mem = (byteView s.mem).write8
      (addr p.work.base (72+(tag p.dst).size)) (UInt8.ofNat (tag p.dst).size).toBitVec := by
    simp only [sealState,atEnd,r.size,trunc_nat,byteView_write]
  have w : Writes (byteView s.mem) (byteView (sealState s).mem)
      (addr p.work.base (72+(tag p.dst).size)) 1 := by
    rw [mem];exact Writes.byte _ _ _
  have stable : Stable p (sealState s) := by
    refine ⟨?_,?_,?_,?_,path.df.trans g.direction⟩
    all_goals simp (config := {decide := true}) [sealState,Regs.get_set_ne,g.stack,g.len,g.output,g.work]
  have intro := r.toIntro.store stable r.live
    (by simp (config := {decide := true}) [sealState,Regs.get_set_ne]) w fit
  refine ⟨path,Frame.work w fit,⟨stable,?_,intro.live,?_,intro.output⟩,?_,intro.register,intro.message⟩
  · rw [Tagged,sealState,Regs.get_set_same,r.size,Plan.suffix,suffix_bytes,ByteArray.size_append,
      BitVec.ofNat_add]
    rfl
  · rw [Plan.suffix,suffix_bytes,mem,← addr_add]
    exact append_byte r.data (by omega) _
  · change s.rip+12#64 = _
    rw [r.pc,addr,BitVec.add_assoc];rfl

#print axioms Intro.store
#print axioms Intro.hash
#print axioms store_tag
#print axioms seal_run
#print axioms TagReady.seal

end Crypto.BlsXmd.X86_64
