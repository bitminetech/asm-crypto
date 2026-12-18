import Proofs.BlsXmd.X86Expand
import Proofs.BlsXmd.X86TagRun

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

variable {msg' : Input q q.msg} {dst' : Input q q.dst}

def Plan.tagCost (p : Plan c) :=
  if p.dst.size ≤ 255 then 4+p.dst.size
  else 25+p.dst.size+p.cost (17+p.dst.size)+2

theorem TagTrace.bound (h : TagTrace p dst ev) : ev.length ≤ p.tagCost := by
  cases h with
  | short small =>
    rw [Plan.tagCost,if_pos small,Input.shortLog,List.length_append,Input.log,copy_length]
    change 3+(p.dst.size+1) ≤ _
    omega
  | @long call big hash =>
    rw [Plan.tagCost,if_neg (by omega)]
    simp only [Input.oversizeLog,Input.log,List.length_append,copy_length]
    change 21+(2+(p.dst.size+1)+1)+call.length+2 ≤ _
    have := hash.bound
    omega

theorem TagTrace.public (same : SamePublic p q) (reg : dst.region = dst'.region)
    (off : dst.offset = dst'.offset) (l : TagTrace p dst ev) (r : TagTrace q dst' trace) :
    ev = trace := by
  cases l with
  | short small =>
    cases r with
    | short _ =>
      simp only [Input.shortLog,Input.log,Input.ptr,reg,off,same.dst,same.base,same.work]
    | long big _ => rw [same.dst] at small;omega
  | long big hash =>
    rw [same.dst] at big hash
    cases r with
    | short small => omega
    | long _ hash' =>
      have eq := hash.public hash' same.image same.base same.sp same.work
      simp only [Plan.literalLog,domainRegion,Plan.data,Input.oversizeLog,Input.log,hashedLog,Input.ptr,
        reg,off,same.base,same.dst,same.work,eq]

def BodyTrace (p : Plan c) (msg : Input p p.msg) (dst : Input p p.dst)
    (events : List Event) : Prop :=
  ∃ tagLog rest, TagTrace p dst tagLog ∧ ExpansionTrace p msg rest ∧ events = tagLog ++ p.sealLog ++ rest

def Plan.bodyCost (p : Plan c) := p.tagCost+3+p.expandCost

theorem BodyTrace.bound (h : BodyTrace p msg dst ev) : ev.length ≤ p.bodyCost := by
  obtain ⟨tagLog,rest,front,loop,rfl⟩ := h
  rw [List.length_append,List.length_append,Plan.bodyCost]
  exact Nat.add_le_add (Nat.add_le_add_right front.bound 3) loop.bound

theorem BodyTrace.public (same : SamePublic p q)
    (msgReg : msg.region = msg'.region) (msgOff : msg.offset = msg'.offset)
    (dstReg : dst.region = dst'.region) (dstOff : dst.offset = dst'.offset)
    (l : BodyTrace p msg dst ev) (r : BodyTrace q msg' dst' trace) :
    ev = trace ∧ p.bodyCost = q.bodyCost := by
  obtain ⟨_,_,tags,body,rfl⟩ := l
  obtain ⟨_,_,tags',body',rfl⟩ := r
  have eq := TagTrace.public same dstReg dstOff tags tags'
  obtain ⟨rest,cost⟩ := body.public body' same msgReg msgOff
  have finishTag : p.sealLog = q.sealLog := by
    simp only [Plan.sealLog,tag_size,same.dst,same.base,same.work]
  rw [eq,finishTag,rest]
  exact ⟨rfl,by simp only [Plan.bodyCost,Plan.tagCost,same.dst,same.cost,cost]⟩

theorem TagStart.body (r : TagStart p msg dst s) (lit : Literal p s) (loaded : Loaded c s) :
    ∃ t log, Path c s log t ∧ Frame p s t ∧ Complete p t ∧ BodyTrace p msg dst log := by
  obtain ⟨_,head,tagPath,f,tagReady,tagTrace⟩ := r.run lit loaded
  obtain ⟨finishTag,g,sealed⟩ := tagReady.seal (loaded.keep tagPath)
  have first := tagPath.append finishTag
  obtain ⟨out,tail,last,h,done,trace⟩ := sealed.expand (loaded.keep first)
  exact ⟨out,_,first.append last,(f.trans g).trans h,done,head,tail,tagTrace,trace,rfl⟩

#print axioms TagTrace.bound
#print axioms TagTrace.public
#print axioms BodyTrace.bound
#print axioms BodyTrace.public
#print axioms TagStart.body

end Crypto.BlsXmd.X86_64
