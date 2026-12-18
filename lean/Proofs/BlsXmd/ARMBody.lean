import Proofs.BlsXmd.ARMTagRun

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 790000
namespace Crypto.BlsXmd.ARM64

open Arm64 (Reg Instr Memory)
open Crypto.ARM64.Imported

open Arm64 hiding State
local notation "CPU" => Arm64.State
open Crypto.HMACSHA256.ARM64 (programAt decodedEvents writeWords writeWords_canRead writeWords_canWrite
  writeWords_outside writeWords_byte read64_byte read64_eq_of_cells)

open Crypto.Baseline
open Crypto.BlsFp12Mul.ARM64 (view view_reg view_sp view_live view_pc view_mem view_scoped code_view)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Poly1305.ARM64 (Replay localInstruction checkStraightLine_permitted)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint stackRegion)
open Crypto.Kzg.Challenge.ARM64 (linked_readable)
open EthLib.Cryptography.Hash.Sha256 renaming hash → sha

open Crypto.ARM64.SHA (PreservedVectors)
open EthLib.Cryptography.Bls.HashToCurve (i2osp)

variable {c : Context} {p : Plan c} {s t u : CPU} {i j n : Nat}
  {site : HashSite} {events : List InstructionObservation} {a : ByteArray}

open Crypto.Reference (ByteList)
open Crypto.HMACSHA256 (EncodedByteList)

open EthLib.Cryptography.Bls.HashToCurve (oversizeDstPrefix)

variable {msg : Input p p.msg} {dst : Input p p.dst}

variable {d : Context} {q : Plan d} {dst' : Input q q.dst}
  {msg' : Input q q.msg} {trace : List InstructionObservation}

noncomputable def Plan.tagCost (p : Plan c) :=
  if p.dst.size ≤ 255 then 3+4*p.dst.size
  else 8+4*p.dst.size+p.cost .dst (17+p.dst.size)+2

theorem TagTrace.bound (h : TagTrace p dst events) : events.length ≤ p.tagCost := by
  cases h with
  | short small => rw [Plan.tagCost,if_pos small,short_length]
  | @long head call big pre hash =>
    obtain ⟨s,_,_,_,rfl⟩ := pre
    rw [Plan.tagCost,if_neg (by omega)]
    simp only [List.length_append,event_count]
    change 7+(1+4*p.dst.size)+call.length+2 ≤ _
    have := hash.bound
    omega

theorem TagTrace.public (same : SamePublic p q) (reg : dst.region = dst'.region)
    (off : dst.offset = dst'.offset) (l : TagTrace p dst events) (r : TagTrace q dst' trace) :
    events = trace := by
  cases l with
  | short small =>
    cases r with
    | short _ =>
      simp only [shortLog,Input.ptr,reg,off,same.dst,same.sp,same.base,same.work]
    | long big _ _ => rw [same.dst] at small;omega
  | long big pre hash =>
    rw [same.dst] at big hash
    cases r with
    | short small => omega
    | long _ pre' hash' =>
      obtain ⟨s,pc,sp,data,rfl⟩ := pre
      obtain ⟨t,pc',sp',data',rfl⟩ := pre'
      have eq := hash.public hash' same.image same.base same.sp same.buffer
      simp only [prefixEvents,pc,pc',sp,sp',data,data',Plan.data,hashedLog,Input.ptr,
        reg,off,same.base,same.sp,same.dst,same.work,eq]

def BodyTrace (p : Plan c) (msg : Input p p.msg) (dst : Input p p.dst)
    (events : List InstructionObservation) : Prop :=
  ∃ tagLog tagged rest, TagTrace p dst tagLog ∧ TagReady p msg tagged ∧
    ExpansionTrace p msg rest ∧ events = tagLog ++ sealEvents tagged ++ rest

noncomputable def Plan.bodyCost (p : Plan c) := p.tagCost+4+p.expandCost

theorem BodyTrace.bound (h : BodyTrace p msg dst events) : events.length ≤ p.bodyCost := by
  obtain ⟨tagLog,s,rest,front,_,loop,rfl⟩ := h
  rw [List.length_append,List.length_append,Plan.bodyCost]
  exact Nat.add_le_add (Nat.add_le_add_right front.bound 4) loop.bound

theorem BodyTrace.public (same : SamePublic p q)
    (msgReg : msg.region = msg'.region) (msgOff : msg.offset = msg'.offset)
    (dstReg : dst.region = dst'.region) (dstOff : dst.offset = dst'.offset)
    (l : BodyTrace p msg dst events) (r : BodyTrace q msg' dst' trace) :
    events = trace ∧ p.bodyCost = q.bodyCost := by
  obtain ⟨_,s,_,tags,x,body,rfl⟩ := l
  obtain ⟨_,t,_,tags',y,body',rfl⟩ := r
  have eq := TagTrace.public same dstReg dstOff tags tags'
  obtain ⟨rest,cost⟩ := body.public body' same msgReg msgOff
  have finishTag : sealEvents s = sealEvents t := by
    simp only [sealEvents,x.pc,y.pc,x.stable.stack,y.stable.stack,x.stable.work,y.stable.work,
      x.size,y.size,tag_size,same.dst,same.sp,same.base,same.buffer]
  rw [eq,finishTag,rest]
  exact ⟨rfl,by simp only [Plan.bodyCost,Plan.tagCost,same.dst,same.cost,cost]⟩

theorem TagStart.body (r : TagStart p msg dst (c.cpu s)) (lit : Literal p (c.cpu s))
    (loaded : ReadyCode c s) :
    ∃ t log, c.Path s log t ∧ Frame p (c.cpu s) (c.cpu t) ∧
      Complete p (c.cpu t) ∧ BodyTrace p msg dst log := by
  obtain ⟨mid,head,tagPath,f,tagReady,tagTrace⟩ := r.run lit loaded
  obtain ⟨finishTag,g,sealed⟩ := tagReady.seal (loaded.keep tagPath).worker_view
  obtain ⟨before,jump,eq⟩ := c.lift finishTag
  rw [eq] at g sealed
  have first := tagPath.append jump
  obtain ⟨out,tail,last,h,done,trace⟩ := sealed.expand (loaded.keep first)
  exact ⟨out,_,first.append last,(f.trans g).trans h,done,
    head,c.cpu mid,tail,tagTrace,tagReady,trace,rfl⟩

#print axioms TagTrace.bound
#print axioms TagTrace.public
#print axioms BodyTrace.bound
#print axioms BodyTrace.public
#print axioms TagStart.body

end Crypto.BlsXmd.ARM64
