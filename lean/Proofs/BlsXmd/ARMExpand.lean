import Proofs.BlsXmd.ARMMessage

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

variable {msg : Input p p.msg} {d : Context} {q : Plan d}
  {msg' : Input q q.msg} {trace : List InstructionObservation}

theorem SeedLog.public (l : SeedLog p msg events) (r : SeedLog q msg' trace)
    (same : SamePublic p q) (input : msg.region = msg'.region) (off : msg.offset = msg'.offset) :
    events = trace := by
  obtain ⟨s,t,u,v,w,a,b,f,g,h,rfl⟩ := l
  obtain ⟨s',t',u',v',w',a',b',f',g',h',rfl⟩ := r
  have data : p.data = q.data := by rw [Plan.data,Plan.data,same.work]
  have first : padEvents s = padEvents s' := by
    simp only [padEvents,a.pc,a'.pc,a.stable.stack,a'.stable.stack,a.stable.data,a'.stable.data,
      same.base,same.sp,data]
  have read : messageEvents t = messageEvents t' := by
    simp only [messageEvents,b.pc,b'.pc,b.stable.stack,b'.stable.stack,b.register,b'.register,
      same.base,same.sp,input]
  have copy : copyLog false u p.msg.size = copyLog false u' q.msg.size := by
    simp only [copyLog,source,Bool.false_eq_true,if_false,f.pc,f'.pc,f.stable.stack,f'.stable.stack,
      f.src,f'.src,f.dest,f'.dest,Input.ptr,input,off,same.msg,same.base,same.work,same.sp]
  have length : putLenEvents v = putLenEvents v' := by
    simp only [putLenEvents,g.pc,g'.pc,g.stable.stack,g'.stable.stack,g.stable.work,g'.stable.work,
      g.dest,g'.dest,same.base,same.sp,same.work,same.buffer,same.msg]
  have tail : copyLog false w p.suffix.size = copyLog false w' q.suffix.size := by
    simp only [copyLog,source,Bool.false_eq_true,if_false,h.pc,h'.pc,h.stable.stack,h'.stable.stack,
      h.src,h'.src,h.dest,h'.dest,same.msg,same.suffix,same.sp,same.work,same.base]
  rw [first,read,copy,length,tail]

def ExpansionTrace (p : Plan c) (msg : Input p p.msg)
    (events : List InstructionObservation) : Prop :=
  ∃ head call before rest,
    SeedLog p msg head ∧ HashLog p .seed p.seedBytes.size call ∧
    Seeded p before ∧ LoopTrace p 0 rest ∧
    events = head ++ call ++ beginBlockEvents before ++ rest

noncomputable def Plan.expandCost (p : Plan c) :=
  16 + 4*p.msg.size + 4*p.suffix.size + p.cost .seed p.seedBytes.size +
    8 + rounds p.n * p.roundCost

theorem ExpansionTrace.bound (h : ExpansionTrace p msg events) :
    events.length ≤ p.expandCost := by
  obtain ⟨head,call,before,rest,pre,hash,_,loop,rfl⟩ := h
  have bound := loop.bound
  have size := hash.bound
  have len : (beginBlockEvents before).length = 8 := rfl
  simp only [List.length_append,pre.length,len,Plan.expandCost]
  rw [Nat.sub_zero] at bound
  omega

theorem ExpansionTrace.public (l : ExpansionTrace p msg events) (r : ExpansionTrace q msg' trace)
    (same : SamePublic p q) (input : msg.region = msg'.region) (off : msg.offset = msg'.offset) :
    events = trace ∧ p.expandCost = q.expandCost := by
  obtain ⟨_,_,_,_,head,hash,first,loop,rfl⟩ := l
  obtain ⟨_,_,_,_,head',hash',first',loop',rfl⟩ := r
  have len : p.seedBytes.size = q.seedBytes.size := by rw [p.packet_size,q.packet_size,same.msg,same.suffix]
  rw [len] at hash
  rw [head.public head' same input off,hash.public hash' same.image same.base same.sp same.buffer,
    first.public first' same,LoopTrace.public same loop loop']
  exact ⟨rfl,by rw [Plan.expandCost,Plan.expandCost,same.msg,same.suffix,same.cost,len,same.n,
    same.round_bound]⟩

theorem Sealed.expand (r : Sealed p msg (c.cpu s)) (loaded : ReadyCode c s) :
    ∃ out log, c.Path s log out ∧ Frame p (c.cpu s) (c.cpu out) ∧
      Complete p (c.cpu out) ∧ ExpansionTrace p msg log := by
  obtain ⟨mid,head,run,f,ready,log⟩ := r.prepare loaded.worker_view
  obtain ⟨before,pre,eq⟩ := c.lift run
  subst mid
  obtain ⟨seeded,call,hash,g,seed,hashTrace⟩ := ready.hash (loaded.keep pre)
  have first := pre.append hash
  obtain ⟨begin,k,start⟩ := seed.start (loaded.keep first).worker_view
  obtain ⟨init,step,seen⟩ := c.lift begin
  rw [seen] at k start
  have path := first.append step
  obtain ⟨out,tail,loop,last,done,loopTrace⟩ := start.finish (loaded.keep path)
  exact ⟨out,_,path.append loop,((f.trans g).trans k).trans last,done,
    head,call,c.cpu seeded,tail,log,hashTrace,seed,loopTrace,rfl⟩

#print axioms SeedLog.public
#print axioms ExpansionTrace.bound
#print axioms ExpansionTrace.public
#print axioms Sealed.expand

end Crypto.BlsXmd.ARM64
