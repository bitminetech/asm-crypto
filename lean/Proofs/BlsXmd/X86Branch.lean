import Proofs.BlsXmd.X86Arguments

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

open Crypto.HMACSHA256.ARM64 (writeWords_word)

def tagRegs (s : Cpu) : Cpu :=
  let b := s.regs.get .rsi
  let off := s.mem.readSize .q (b+8#64)
  let count := s.mem.readSize .q (b+16#64)
  {s with regs := ((s.regs.set .r15 off).set .r15 (off+b)).set .r8 count
          flags := Flags.add .q off b s.flags
          rip := s.rip+11#64}

def tagBranch (s : Cpu) : Cpu :=
  let n := s.regs.get .r8
  {s with flags := Flags.sub .q n 255#64 s.flags
          rip := if n.toNat ≤ 255 then s.rip+85#64 else s.rip+9#64}

def readRows (b : Val) : Rows := [[rd (b+8#64)],[],[rd (b+16#64)]]

theorem readTag_run (live : s.ms = none) : X86.run readTag s = tagRegs s ∧
    rangeEvents readTag s = record s.rip readTag (readRows (s.regs.get .rsi)) := by
  simp (disch := exact live) only [readTag,X86.run,List.foldl_cons,List.foldl_nil,record,
    rangeEvents,readRows,readQ,addRR]
  simp (config := {decide := true}) [tagRegs,Regs.get_set_ne,BitVec.add_assoc,localAccesses,
    dataAccesses,operandAccess,Ea.addr,Ea.offset,Size.bytes,rd]

theorem belowEqual (x y : Val) (f : Flags) :
    Cc.be.eval (Flags.sub .q x y f) = decide (x.toNat ≤ y.toNat) := by
  apply Bool.eq_iff_iff.mpr
  have zero : x - y = 0#64 ↔ x = y := by bv_omega
  simp [Cc.eval,Flags.sub,Flags.subCF,Flags.fromResult,Flags.subResult,Value.isZero,
    Value.uval,Value.trunc_q,zero]
  have inj : x = y ↔ x.toNat = y.toNat := ⟨congrArg BitVec.toNat,BitVec.eq_of_toNat_eq⟩
  rw [inj]
  omega

theorem compareTag_run (live : s.ms = none) (can : canonical (s.rip+85#64) = true) :
    X86.run compareTag s = tagBranch s ∧
    rangeEvents compareTag s = record s.rip compareTag [[],[]] := by
  simp only [compareTag,X86.run,List.foldl_cons,List.foldl_nil,record,
    rangeEvents,cmpRI _ _ _ _ live]
  rw [branch _ _ _ (by exact live) (by simpa [BitVec.add_assoc] using can)]
  simp [tagBranch,belowEqual,BitVec.add_assoc,localAccesses,dataAccesses,operandAccess]

def Input.testLog (x : Input p a) :=
  record (addr c.base 40) readTag (readRows x.region.base) ++
    record (addr c.base 51) compareTag [[],[]]

def tagTest (s : Cpu) := tagBranch (tagRegs s)

theorem BoundArgs.test (r : BoundArgs p msg dst s) (loaded : Loaded c s) :
    Path c s dst.testLog (tagTest s) ∧ Frame p s (tagTest s) ∧
    TagStart p msg dst (tagTest s) ∧ Literal p (tagTest s) := by
  have cap := dst.extent
  have off : Granted c.auth (rd (dst.region.base+8#64)) := dst.read (i := 8) (by omega)
  have len : Granted c.auth (rd (dst.region.base+16#64)) := dst.read (i := 16) (by omega)
  obtain ⟨run,seen⟩ := readTag_run r.live
  have path := loaded.worker.recorded (checked_readTag_40 c.image) r.pc
    (by rw [run];exact r.live) seen (by simp [readRows,r.dstReg,off,len])
  rw [run,r.pc,r.dstReg] at path
  have pc : (tagRegs s).rip = addr c.base 51 := by
    change s.rip+11#64 = _
    rw [r.pc,addr,BitVec.add_assoc];rfl
  have can : canonical ((tagRegs s).rip+85#64) = true := by
    rw [pc,addr,BitVec.add_assoc];exact loaded.canonical (k := 136) (by decide)
  obtain ⟨finish,rows⟩ := compareTag_run (s := tagRegs s) r.live can
  have last := (loaded.worker.keep path).recorded (checked_compareTag_51 c.image) pc
    (by rw [finish];exact r.live) rows (by simp)
  rw [pc,finish] at last
  have all := path.append last
  have g := r.stable
  have st : Stable p (tagTest s) := by
    refine ⟨?_,?_,?_,?_,all.df.trans g.direction⟩
    all_goals simp (config := {decide := true}) [tagTest,tagBranch,tagRegs,Regs.get_set_ne,
      g.stack,g.len,g.work,g.output]
  have enc : EncodedByteList (byteView s.mem) dst.region.base dst.list := r.tag
  have size : (tagRegs s).regs.get .r8 = BitVec.ofNat 64 p.dst.size := by
    simp only [tagRegs,Regs.get_set_same,r.dstReg,byteView_read64];exact enc.count
  refine ⟨all,Frame.unchanged rfl,
    ⟨⟨st,r.live,r.output,?_,r.message⟩,?_,?_,size,r.tag⟩,⟨r.literal.valid,r.literal.held,r.literal.apart,r.literal.data⟩⟩
  · simp (config := {decide := true}) [tagTest,tagBranch,tagRegs,Regs.get_set_ne,r.register]
  · have dom := p.domain.dst
    simp only [tagTest,tagBranch,size,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show p.dst.size < 2^64 by omega),
      pc,Plan.tagPC]
    split <;> rw [addr,BitVec.add_assoc] <;> rfl
  · simp (config := {decide := true}) only [tagTest,tagBranch,tagRegs,Regs.get_set_ne,Regs.get_set_same,
      r.dstReg,byteView_read64]
    erw [BitVec.add_comm,enc.offset];rfl

#print axioms readTag_run
#print axioms belowEqual
#print axioms compareTag_run
#print axioms BoundArgs.test

end Crypto.BlsXmd.X86_64
