import Proofs.BlsXmd.ARMOversize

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

def hashedLog (p : Plan c) : List InstructionObservation :=
  let pc := addr c.base 156
  [⟨pc,pc+4,p.sp,p.sp,[]⟩,⟨pc+4,pc+36,p.sp,p.sp,[]⟩]

theorem hashed_return (h : Intro p msg (c.cpu s))
    (call : c.Call s t .dst p.longInput events) (big : 255 < p.dst.size)
    (loaded : ReadyCode c t) :
    ∃ out, c.Path t (hashedLog p) out ∧ Frame p (c.cpu t) (c.cpu out) ∧
      TagReady p msg (c.cpu out) := by
  have intro := h.hash call
  have g := intro.stable
  obtain ⟨pc,_,_,digest,_⟩ := call.returned
  have here : (c.cpu t).pc = addr c.base 156 := pc
  have log : hashedEvents (c.cpu t) = hashedLog p := by
    rw [hashedEvents,here,g.stack];rfl
  let after := hashedState (c.cpu t)
  have st : Stable p after := ⟨g.stack,g.live,g.len,g.work,g.output,g.data,g.rights⟩
  have plain : Plain (c.cpu t) after := ⟨rfl,rfl,rfl,rfl⟩
  have path := c.fragment (tag_exact c.image).2.1 here loaded.worker_view st.live
    (hashed_step (c.cpu t)) ((hashed_events (c.cpu t)).trans log)
  have pos : s.readReg64 .x22 + HashSite.dst.result.zeroExtend 64 = addr p.work.base 72 := by
    have work : s.readReg64 .x22 = p.buf := h.stable.work
    rw [work,Plan.buf,addr,BitVec.add_assoc];rfl
  rw [pos] at digest
  have result : TagReady p msg after := by
    refine ⟨⟨st,intro.output,intro.register,intro.message⟩,?_,?_,?_⟩
    · change (c.cpu t).pc+36 = _
      rw [here,addr,BitVec.add_assoc];rfl
    · rw [tag_size,if_pos big];rfl
    · rw [tag,if_pos big];exact digest
  obtain ⟨out,run,eq⟩ := c.lift path
  refine ⟨out,run,?_,?_⟩
  · rw [← eq];exact plain.unchanged rfl
  · rw [← eq];exact result

def PrefixLog (p : Plan c) (dst : Input p p.dst) (events : List InstructionObservation) : Prop :=
  ∃ s, s.pc = addr c.base 76 ∧ s.sp = p.sp ∧ s.readReg64 .x26 = p.data ∧
    events = prefixEvents s ++ copyEvents (addr c.base 104) p.sp dst.ptr
      (addr p.work.base 385) p.dst.size p.dst.size

theorem TagStart.long (r : TagStart p msg dst (c.cpu s)) (big : 255 < p.dst.size)
    (lit : Literal p (c.cpu s)) (loaded : ReadyCode c s) :
    ∃ t head call, c.Path s (head ++ call ++ hashedLog p) t ∧
      Frame p (c.cpu s) (c.cpu t) ∧ TagReady p msg (c.cpu t) ∧
      PrefixLog p dst head ∧ HashLog p .dst (17+p.dst.size) call := by
  obtain ⟨first,f,pre⟩ := r.prefixed big lit loaded.worker_view
  obtain ⟨second,g,intro,ready⟩ := pre.copy (first.keeps_code loaded.worker_view)
  have pc := r.pc
  rw [Plan.tagPC,if_neg (by omega)] at pc
  have log : PrefixLog p dst (prefixEvents (c.cpu s) ++
      copyLog true (prefixState (c.cpu s)) p.dst.size) := by
    refine ⟨_,pc,r.stable.stack,r.stable.data,?_⟩
    simp only [copyLog,source,if_true,pre.pc,pre.stable.stack,pre.src,pre.dest]
  obtain ⟨mid,path,eq⟩ := c.lift (first.append second)
  have frame := f.trans g
  rw [eq] at intro ready frame
  obtain ⟨hash,events,jump,call⟩ := c.invoke ready (loaded.keep path)
  have setup := path.append jump
  obtain ⟨out,ret,endFrame,result⟩ := hashed_return intro call big (loaded.keep setup)
  exact ⟨out,_,events,setup.append ret,(frame.trans (call_frame intro.stable call)).trans endFrame,
    result,log,mid,hash,p.longInput,call,ready.pc,intro.stable.stack,intro.stable.work,
    oversize_size,p.domain.dst⟩

inductive TagTrace (p : Plan c) (dst : Input p p.dst) : List InstructionObservation → Prop where
  | short (small : p.dst.size ≤ 255) : TagTrace p dst (shortLog p dst)
  | long {head call} (big : 255 < p.dst.size) (pre : PrefixLog p dst head)
      (hash : HashLog p .dst (17+p.dst.size) call) : TagTrace p dst (head ++ call ++ hashedLog p)

theorem TagStart.run (r : TagStart p msg dst (c.cpu s)) (lit : Literal p (c.cpu s))
    (loaded : ReadyCode c s) :
    ∃ t trace, c.Path s trace t ∧ Frame p (c.cpu s) (c.cpu t) ∧
      TagReady p msg (c.cpu t) ∧ TagTrace p dst trace := by
  by_cases small : p.dst.size ≤ 255
  · obtain ⟨mid,path,frame,ready⟩ := r.short small loaded.worker_view
    obtain ⟨out,run,eq⟩ := c.lift path
    subst mid
    exact ⟨out,_,run,frame,ready,.short small⟩
  · have big := Nat.lt_of_not_ge small
    obtain ⟨out,head,call,path,frame,ready,log,hash⟩ := r.long big lit loaded
    exact ⟨out,_,path,frame,ready,.long big log hash⟩

#print axioms hashed_return
#print axioms TagStart.long
#print axioms TagStart.run

end Crypto.BlsXmd.ARM64
