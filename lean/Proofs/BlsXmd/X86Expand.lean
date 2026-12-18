import Proofs.BlsXmd.X86SeedTail
import Proofs.BlsXmd.X86Pad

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

variable {msg : Input p p.msg} {msg' : Input q q.msg}

def Plan.seedLog (p : Plan c) (msg : Input p p.msg) :=
  p.padLog ++ msg.messageLog ++ p.lengthLog ++ suffixLog p true (67+p.msg.size)

theorem Sealed.prepare (r : Sealed p msg s) (loaded : Loaded c s) :
    ∃ t, Path c s (p.seedLog msg) t ∧ Frame p s t ∧ WithTag p t ∧
      Packet c p.sp p.work t .seed p.seedBytes := by
  obtain ⟨u,pad,f,h⟩ := r.pad loaded
  obtain ⟨v,copy,g,m⟩ := h.copy (loaded.keep pad)
  have prev := pad.append copy
  obtain ⟨put,k,measured,pc,dst,bytes⟩ := m.length (loaded.keep prev)
  have front := prev.append put
  have fit : Fits p.work.bytes p.seedBytes := (fits_seed p.domain p.n).monotone p.workspaceFits
  rw [p.seed_eq] at fit
  obtain ⟨out,path,stable,tag,w,args⟩ := measured.stable.appendTag measured.tag measured.live
    true pc dst bytes measured.suffix fit (loaded.keep front)
  rw [length_size] at path w
  have cap := p.bound
  have sf := p.suffix_size
  have bound : 368+(67+p.msg.size)+p.suffix.size ≤ p.work.bytes := by omega
  refine ⟨out,front.append path,((f.trans g).trans k).trans (Frame.work w bound),
    measured.store stable tag args.live w (by omega) bound,?_⟩
  rw [p.seed_eq];exact args

theorem WithTag.hash (h : WithTag p s) (args : Packet c p.sp p.work s .seed p.seedBytes)
    (loaded : Loaded c s) :
    ∃ t log, Path c s log t ∧ Frame p s t ∧ Seeded p t ∧ HashLog p .seed p.seedBytes.size log := by
  obtain ⟨out,log,path,run⟩ := args.execute p.window loaded
  have cap := p.bound
  have sf := p.suffix_size
  refine ⟨_,_,path,Frame.hash run,⟨h.stable.hash run path,h.tag.hash run,run.result.live,run.pc,
    ⟨run.data,h.suffix.slice p.window.valid (by omega) (run.beforeHeader (by omega) ?_)⟩,
    h.output.hash run⟩,_,_,_,run,rfl⟩
  exact .inr (by decide)

def ExpansionTrace (p : Plan c) (msg : Input p p.msg) (events : List Event) : Prop :=
  ∃ call rest, HashLog p .seed p.seedBytes.size call ∧ LoopTrace p 0 rest ∧
    events = p.seedLog msg ++ call ++ p.beginLog ++ rest

def Plan.expandCost (p : Plan c) :=
  35+p.msg.size+p.suffix.size + p.cost p.seedBytes.size + 20 + rounds p.n * p.roundCost

theorem Plan.seed_count (p : Plan c) (msg : Input p p.msg) :
    (p.seedLog msg).length = 35+p.msg.size+p.suffix.size := by
  have pad : p.padLog.length = 18 := rfl
  have bytes : p.lengthLog.length = 6 := rfl
  have head : (record (addr c.base 225) messageArgs (messageRows msg.region.base)).length = 4 := rfl
  simp only [Plan.seedLog,Input.messageLog,Input.log,List.length_append,copy_length,suffix_sizeLog,
    pad,head,bytes]
  omega

theorem ExpansionTrace.bound (h : ExpansionTrace p msg ev) : ev.length ≤ p.expandCost := by
  obtain ⟨call,rest,hash,loop,rfl⟩ := h
  have bound := loop.bound
  have size := hash.bound
  have len : p.beginLog.length = 20 := rfl
  simp only [List.length_append,p.seed_count,len,Plan.expandCost]
  rw [Nat.sub_zero] at bound
  omega

theorem SamePublic.seedLog (h : SamePublic p q) (input : msg.region = msg'.region)
    (off : msg.offset = msg'.offset) : p.seedLog msg = q.seedLog msg' := by
  simp only [Plan.seedLog,Plan.padLog,Input.messageLog,Input.log,Input.ptr,Plan.lengthLog,suffixLog,
    h.fill,input,off,h.base,h.msg,h.work,h.suffix]

theorem ExpansionTrace.public (l : ExpansionTrace p msg ev) (r : ExpansionTrace q msg' trace)
    (same : SamePublic p q) (input : msg.region = msg'.region) (off : msg.offset = msg'.offset) :
    ev = trace ∧ p.expandCost = q.expandCost := by
  obtain ⟨_,_,hash,loop,rfl⟩ := l
  obtain ⟨_,_,hash',loop',rfl⟩ := r
  have len : p.seedBytes.size = q.seedBytes.size := by rw [p.packet_size,q.packet_size,same.msg,same.suffix]
  rw [len] at hash
  rw [same.seedLog input off,hash.public hash' same.image same.base same.sp same.work,
    same.beginLog,LoopTrace.public same loop loop']
  exact ⟨rfl,by rw [Plan.expandCost,Plan.expandCost,same.msg,same.suffix,same.cost,len,same.n,
    same.round_bound]⟩

theorem Sealed.expand (r : Sealed p msg s) (loaded : Loaded c s) :
    ∃ out log, Path c s log out ∧ Frame p s out ∧ Complete p out ∧ ExpansionTrace p msg log := by
  obtain ⟨mid,pre,f,ready,args⟩ := r.prepare loaded
  obtain ⟨seeded,call,hash,g,seed,hashTrace⟩ := ready.hash args (loaded.keep pre)
  have first := pre.append hash
  obtain ⟨_,begin,k,start⟩ := seed.start (loaded.keep first)
  have front := first.append begin
  obtain ⟨out,rest,run,frame,post,loop⟩ := start.finish (loaded.keep front)
  exact ⟨_,_,front.append run,((f.trans g).trans k).trans frame,post,call,rest,hashTrace,loop,rfl⟩

#print axioms Sealed.prepare
#print axioms WithTag.hash
#print axioms Plan.seed_count
#print axioms ExpansionTrace.bound
#print axioms SamePublic.seedLog
#print axioms ExpansionTrace.public
#print axioms Sealed.expand

end Crypto.BlsXmd.X86_64
