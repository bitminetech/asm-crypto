import Proofs.BlsXmd.ARMIndex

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

def Plan.indexLog (p : Plan c) : List InstructionObservation :=
  let pc := addr c.base 368
  let sp := p.sp
  [⟨pc,pc+4,sp,sp,[]⟩,
   ⟨pc+4,pc+8,sp,sp,[⟨true,p.data+32,1⟩]⟩,
   ⟨pc+8,pc+12,sp,sp,[]⟩,
   ⟨pc+12,pc+16,sp,sp,[⟨false,p.buf+328,8⟩]⟩] ++
    copyEvents (addr c.base 384) sp (addr p.work.base 72) (addr p.work.base 401)
      p.suffix.size p.suffix.size

theorem Plan.index_length (p : Plan c) : p.indexLog.length = 5+4*p.suffix.size := by
  unfold Plan.indexLog
  rw [List.length_append,event_count]
  change 4+(1+4*p.suffix.size) = _
  omega

theorem RoundStart.prepare (h : RoundStart p s i)
    (loaded : (c.code .worker).CodeLoaded s.mem) :
    ∃ t, c.Local s p.indexLog t ∧ Frame p s t ∧ BlockReady p t i := by
  obtain ⟨run,f,st⟩ := h.indexed loaded
  obtain ⟨copy,g,ready⟩ := st.copied (run.keeps_code loaded)
  have eq : indexEvents s ++ copyLog false (indexState s) p.suffix.size = p.indexLog := by
    simp only [indexEvents,copyLog,source,Bool.false_eq_true,if_false,h.pc,
      h.stable.stack,h.stable.work,h.stable.data,st.pc,st.stable.stack,st.dest,st.source]
    rfl
  rw [← eq]
  exact ⟨_,run.append copy,f.trans g,ready⟩

theorem BlockReady.prepare (r : BlockReady p s i) :
    Prepared c.sc c.image.fast c.image c.base s .block p.work (p.pre i) := by
  have h := r.stable
  refine ⟨?_,p.fits i,h.rights,r.pc,h.live,h.work,count_hash _ (by decide) ?_,?_⟩
  · rw [h.stack];exact p.window
  · rw [h.data];exact r.cursor
  · rw [h.work,p.buf_data];exact r.payload

theorem BlockReady.after (r : BlockReady p (c.cpu s) i)
    (run : c.Call s t .block (p.pre i) events) :
    Frame p (c.cpu s) (c.cpu t) ∧ Hashed p (c.cpu t) i := by
  have h := r.stable
  have stable := h.returned run
  obtain ⟨pc,_,_,data,_⟩ := run.returned
  refine ⟨call_frame h run,⟨stable,r.material.block h run,r.output.hash h run,
    r.active,(kept_reg run 9).trans r.counter,(kept_reg run 10).trans r.position⟩,pc,?_⟩
  have pos : s.readReg64 .x22 + HashSite.block.result.zeroExtend 64 = addr p.work.base 40 := by
    have reg : s.readReg64 .x22 = p.buf := h.work
    rw [reg,Plan.buf,addr,BitVec.add_assoc]
    rfl
  rw [pos] at data
  exact data

def HashLog (p : Plan c) (site : HashSite) (len : Nat)
    (events : List InstructionObservation) : Prop :=
  ∃ s t a, c.Call s t site a events ∧ s.pc = addr c.base (site.atPC-28) ∧
    s.sp = p.sp ∧ s.readReg64 .x22 = p.buf ∧ a.size = len ∧ len < 2^61

noncomputable def Plan.cost (p : Plan c) (site : HashSite) (len : Nat) :=
  callCost c.image c.base p.sp p.buf site len c.image.fast

theorem HashLog.bound (h : HashLog p site n events) : events.length ≤ p.cost site n := by
  obtain ⟨_,_,a,run,_,sp,work,rfl,len⟩ := h
  have b := run.bound len
  rw [sp,work] at b
  exact b

theorem HashLog.public {d : Context} {q : Plan d} {trace : List InstructionObservation}
    (l : HashLog p site n events) (r : HashLog q site n trace)
    (image : c.image = d.image) (base : c.base = d.base) (sp : p.sp = q.sp)
    (work : p.buf = q.buf) : events = trace := by
  obtain ⟨s,t,a,x,pc,st,buf,len,_⟩ := l
  obtain ⟨s',t',a',y,pc',st',buf',len',_⟩ := r
  unfold Context.Call at x y
  rw [image,base] at x
  exact x.public y (by rw [pc,pc',base]) (by rw [st,st',sp])
    (by rw [buf,buf',work]) (len.trans len'.symm)

theorem RoundStart.hash (r : RoundStart p (c.cpu s) i) (loaded : ReadyCode c s) :
    ∃ t trace, c.Path s (p.indexLog ++ trace) t ∧ Frame p (c.cpu s) (c.cpu t) ∧
      Hashed p (c.cpu t) i ∧ HashLog p .block (33+p.suffix.size) trace := by
  obtain ⟨before,step,frame,ready⟩ := r.prepare loaded.worker_view
  obtain ⟨mid,path,eq⟩ := c.lift step
  subst before
  obtain ⟨out,log,full,run⟩ := c.invoke ready.prepare (loaded.keep path)
  obtain ⟨next,done⟩ := ready.after run
  have len := p.pre_size i
  have bound := p.suffix_size
  exact ⟨out,log,.append path full,frame.trans next,done,mid,out,p.pre i,run,ready.pc,
    ready.stable.stack,ready.stable.work,len,by omega⟩

#print axioms Plan.index_length
#print axioms RoundStart.prepare
#print axioms BlockReady.prepare
#print axioms BlockReady.after
#print axioms HashLog.bound
#print axioms HashLog.public
#print axioms RoundStart.hash

end Crypto.BlsXmd.ARM64
