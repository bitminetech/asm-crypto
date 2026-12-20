import Proofs.KzgVerifyBlobKzgProofBatch.X86LinearState
import Proofs.KzgVerifyBlobKzgProofBatch.X86Shift
import Proofs.KzgCellChallenge.X86Replay

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 1500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.LinearArgs
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event linear)
open Crypto.X86_64.Linked (Family LinkedReplay CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded fetch_loaded)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.Kzg.BatchImages.X86_64 (decodeChunk)
open Crypto.Kzg.CellChallenge.X86_64 (Form observes supported supported_form eventsFor Ready word_linear)
open Crypto.ChaCha20.X86_64 (execute)

open Block (family replay_sequence)

def launch (l : Linear) (p : Placement) (base : Val) (s : Cpu) :=
  Calls.entered p (call l) base (execute (ops l) s)

def fullLog (l : Linear) (p : Placement) (s : Cpu) :=
  eventsFor (ops l) s ++ [(s.rip + 62#64,Calls.call p (call l),Calls.callPush s)]


open Crypto.Baseline (Region)
open Crypto.Kzg.G1Lincomb.X86_64 (request)

theorem request_entered (s : Cpu) (l : Linear) (p : Placement) (base : Val) (n : Nat) :
    request (Calls.entered p (call l) base s) n (37160 + 32*n) = request s n (37160 + 32*n) := by
  simp (config := {decide := true}) [request,Calls.entered,Regs.get_set_ne]

theorem Layout.launch_args {l : Linear} {r : Region} {n : Nat} {s : Cpu} (h : Layout l r n s)
    (p : Placement) (base : Val) (live : s.ms = none) :
    request (launch l p base s) n (37160 + 32*n) = l.request r n :=
  (request_entered (execute (ops l) s) l p base n).trans (h.args live)

theorem run (l : Linear) (adx : Bool) {p : Placement} (base : Val) (s : Cpu) (rights : Authority)
    (placed : p ∈ Calls.profiles adx) (pc : s.rip = base + BitVec.ofNat 64 (offset l))
    (image : loaded (Calls.bytes adx p) base s) (text : CodeAuthority (Calls.bytes adx p) base rights)
    (live : s.ms = none) (ready : Ready rights s (ops l))
    (can : canonical (target p (call l) base) = true)
    (push : PermittedAccesses rights (execute (ops l) s) (Calls.call p (call l)) (Calls.callPush s)) :
    let t := launch l p base s
    LinkedReplay (family (Calls.bytes adx p) base) rights s (fullLog l p s) t ∧
    t.rip = target p (call l) base ∧
    PointArgs.sp t = PointArgs.sp s - 8#64 ∧ t.mem = (written s).writeSize .q (PointArgs.sp s - 8#64) (link 5 (call l) base) ∧ t.ms = none := by
  obtain ⟨_,front,_,obs⟩ := replay_sequence (linked l adx placed).1 pc text image ready
  rw [obs] at front
  let u := execute (ops l) s
  have path : LinkedReplay (family (Calls.bytes adx p) base) rights s (eventsFor (ops l) s) u := front
  obtain ⟨_,_,_,_,_,pos,stack,mem,health⟩ := effect l s live
  have atCall : u.rip = base + BitVec.ofNat 64 (call l).1 := by
    unfold u
    rw [pos,pc,BitVec.add_assoc]
    cases l <;> rfl
  obtain ⟨fit,ok⟩ := extract (Calls.all_sites adx) placed (linked l adx placed).2
  have dec : Crypto.X86_64.FieldReplay.decodeAt decodeChunk (Calls.bytes adx p)
      (call l).1 = some (Calls.call p (call l)) := of_decide_eq_true ok
  have fetch := fetch_loaded (path.keeps_code text image) atCall fit dec
  have edge : LinkedReplay (family (Calls.bytes adx p) base) rights u
      [(u.rip,Calls.call p (call l),Calls.callPush u)] (step (Calls.call p (call l)) u) :=
    .step (family := family (Calls.bytes adx p) base) (r := ()) health fetch (.basic (.direct _)) rfl
      (by rw [show Calls.callPush u = Calls.callPush s by unfold Calls.callPush; rw [stack]]
          exact push) (.nil _)
  rw [Calls.call_effect _ _ _ atCall health can] at edge
  have logPc : u.rip = s.rip + 62#64 := pos
  have same : Calls.callPush u = Calls.callPush s := by
    unfold Calls.callPush u
    rw [stack]
  rw [same,logPc] at edge
  refine ⟨path.append edge,rfl,?_,?_,health⟩
  all_goals simp (config := {decide := true}) [launch,Calls.entered,PointArgs.sp,mem,stack]

#print axioms request_entered
#print axioms Layout.launch_args
#print axioms run
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.LinearArgs
