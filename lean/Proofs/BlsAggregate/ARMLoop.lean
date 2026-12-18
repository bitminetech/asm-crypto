import Proofs.BlsAggregate.ARMParse
import Proofs.BlsAggregate.ARMAdd
import Proofs.BlsAggregate.ARMCompress
import Proofs.BlsAggregate.ARMLaunchTrace
import Proofs.BlsAggregate.ARMRotationPath
import Proofs.BlsAggregate.Fold

set_option maxRecDepth 22000
set_option maxHeartbeats 3600000
namespace Crypto.BlsAggregate.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open EthLib.Cryptography.Bls (G1 G2 BLSSignature)

def Reached (o s : State) := ∃ e, LinkedExecution (imageAt o.pc) o e s

structure Public (o b : State) : Prop where
  pc : o.pc = b.pc
  stack : o.sp = b.sp
  layout : header o = header b
  dest : (output o).base = (output b).base

structure LoopResources (o : State) : Prop where
  placed : Placed o
  code : (wrapper o.pc).CodeLoaded o.mem
  aligned : (addBase o.pc).toNat % 4 = 0
  parse : ∀ {s i k p}, Reached o s → i < (header o).count → Parsing o i k p s →
    ∃ a : BlsG2Uncompress.ARM64.ImageInvocation (parseBase o.pc), a.cpu = s
  add : ∀ {s i p q}, Reached o s → Summing o i p q s →
    ∃ a : BlsG2Add.ARM64.Resources (addBase o.pc), a.cpu = s
  compress : ∀ {s p}, Reached o s → Encoding o p s →
    ∃ a : BlsG2Compress.ARM64.Caller (compressBase o.pc), a.cpu = s

def model (o : State) : LoopModel State InstructionObservation where
  path := LinkedExecution (imageAt o.pc)
  append := fun l r => l.append r
  ready := fun i ks p s => Reached o s ∧ RoundReady o i ks p s
  done := fun result s => Reached o s ∧ match result with
    | .ok p => Compressing o p s
    | .error _ => Rejected o s
  nil := by
    intro s p h
    change Reached o s ∧ Compressing o p s at h
    exact .nil _ h.2.position.live

variable {o b s t u : State} {i off : Nat} {p q : G2} {k : BLSSignature} {tail : Signatures}

theorem Reached.more {e} (r : Reached o s) (run : LinkedExecution (imageAt o.pc) s e t) :
    Reached o t := by
  obtain ⟨_,prev⟩ := r
  exact ⟨_,prev.append run⟩

theorem Reached.code (r : Reached o s) (a : LoopResources o) : (wrapper o.pc).CodeLoaded s.mem := by
  obtain ⟨_,prev⟩ := r
  exact prev.keeps_code a.code

theorem Public.positions (same : Public o b) (l : Position o i off s) (r : Position b i off t) :
    s.pc = t.pc ∧ s.sp = t.sp ∧ s.readReg64 .x22 = t.readReg64 .x22 := by
  have eq : layoutAt o = layoutAt b := by rw [layoutAt,layoutAt,same.stack]
  exact ⟨by rw [l.pc,r.pc,same.pc],by rw [l.regs.stack,r.regs.stack,eq],
    by rw [l.regs.count,r.regs.count,same.layout]⟩

def parseBound := 3 + BlsG2Uncompress.ARM64.pairedBound + 1
def sumBound := 4 + BlsG2Add.ARM64.stepsBound + 6
def roundBound := parseBound + sumBound

theorem parsed_pair (same : Public o b) (a : LoopResources o) (d : LoopResources b)
    (rs : Reached o s) (rt : Reached b t)
    (l : RoundReady o i (k::tail) p s) (r : RoundReady b i (k::tail) p t) :
    ∃ e x y, LinkedExecution (imageAt o.pc) s e (tested x) ∧ LinkedExecution (imageAt b.pc) t e (tested y) ∧
      e.length ≤ parseBound ∧ Decompressed o i k p x ∧ Decompressed b i k p y := by
  have pa := parse_path o.pc s l.position.pc (rs.code a) l.position.live
  have pb := parse_path b.pc t r.position.pc (rt.code d) r.position.live
  have ha := l.parse a.placed
  have hb := r.parse d.placed
  have ca : (header o).Cursor o.mem i k tail := ⟨l.suffix⟩
  have cb : (header b).Cursor b.mem i k tail := ⟨r.suffix⟩
  obtain ⟨left,ea⟩ := a.parse (rs.more pa) ca.inside ha
  have other : ∃ c : BlsG2Uncompress.ARM64.ImageInvocation (parseBase o.pc), c.cpu = parseEntry t := by
    rw [same.pc];exact d.parse (rt.more pb) cb.inside hb
  obtain ⟨right,eb⟩ := other
  rw [← ea] at ha pa
  rw [← eb] at hb pb
  obtain ⟨x,y,e,n,ax,bx,hx,hy⟩ := parse_children a.placed d.placed same.pc same.stack same.layout ha hb
  have ga := gate_path o.pc x hx.position.pc ((rs.more (pa.append ax)).code a) hx.position.live
  have gb := gate_path b.pc y hy.position.pc ((rt.more (pb.append bx)).code d) hy.position.live
  obtain ⟨pc,sp,_⟩ := same.positions l.position r.position
  obtain ⟨args,len⟩ := parse_public s t pc sp
  obtain ⟨pc',sp',_⟩ := same.positions hx.position hy.position
  have gates : decodedEvents gate x = decodedEvents gate y := by
    rw [gate_events,gate_events,pc',sp',hx.data.status,hy.data.status]
  rw [← args] at pb
  rw [← gates] at gb
  refine ⟨_,x,y,(pa.append ax).append ga,(pb.append bx).append gb,?_,hx,hy⟩
  rw [List.length_append,List.length_append,len,gate_events,List.length_singleton]
  unfold parseBound;omega

#print axioms Reached.more
#print axioms Reached.code
#print axioms Public.positions
#print axioms parsed_pair

end Crypto.BlsAggregate.ARM64
