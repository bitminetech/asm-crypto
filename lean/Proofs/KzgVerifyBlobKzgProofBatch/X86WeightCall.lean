import Proofs.KzgVerifyBlobKzgProofBatch.X86WeightArgs
import Proofs.KzgVerifyBlobKzgProofBatch.X86Shift
import Proofs.KzgCellChallenge.X86Replay

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 40000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.WeightArgs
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

def launch (products : Bool) (p : Placement) (base : Val) (s : Cpu) :=
  Calls.entered p (call products) base (execute (ops products) s)

def fullLog (products : Bool) (p : Placement) (s : Cpu) :=
  eventsFor (ops products) s ++ [(s.rip + BitVec.ofNat 64 (size products),Calls.call p (call products),Calls.callPush s)]

theorem run (products adx : Bool) {p : Placement} (base : Val) (s : Cpu) (rights : Authority)
    (placed : p ∈ Calls.profiles adx) (pc : s.rip = base + BitVec.ofNat 64 (offset products))
    (image : loaded (Calls.bytes adx p) base s) (text : CodeAuthority (Calls.bytes adx p) base rights)
    (live : s.ms = none) (ready : Ready rights s (ops products))
    (can : canonical (target p (call products) base) = true)
    (push : PermittedAccesses rights (execute (ops products) s) (Calls.call p (call products)) (Calls.callPush s)) :
    let t := launch products p base s
    LinkedReplay (family (Calls.bytes adx p) base) rights s (fullLog products p s) t ∧
    t.rip = target p (call products) base ∧ PointArgs.sp t = PointArgs.sp s - 8#64 ∧
    t.regs.get .rdi = arg0 products s ∧ t.regs.get .rsi = arg1 products s ∧
    t.regs.get .rdx = arg2 products s ∧
    t.mem = s.mem.writeSize .q (PointArgs.sp s - 8#64)
      (link 5 (call products) base) ∧ t.ms = none := by
  obtain ⟨_,front,_,obs⟩ := replay_sequence (linked products adx placed).1 pc text image ready
  rw [obs] at front
  let u := execute (ops products) s
  have path : LinkedReplay (family (Calls.bytes adx p) base) rights s (eventsFor (ops products) s) u := front
  obtain ⟨inp,count,dest,pos,stack,mem,health⟩ := effect products s live
  have atCall : u.rip = base + BitVec.ofNat 64 (call products).1 := by
    unfold u
    rw [pos,pc,BitVec.add_assoc]
    cases products <;> rfl
  obtain ⟨fit,ok⟩ := extract (Calls.all_sites adx) placed (linked products adx placed).2
  have dec : Crypto.X86_64.FieldReplay.decodeAt decodeChunk (Calls.bytes adx p)
      (call products).1 = some (Calls.call p (call products)) := of_decide_eq_true ok
  have fetch := fetch_loaded (path.keeps_code text image) atCall fit dec
  have edge : LinkedReplay (family (Calls.bytes adx p) base) rights u
      [(u.rip,Calls.call p (call products),Calls.callPush u)] (step (Calls.call p (call products)) u) :=
    .step (family := family (Calls.bytes adx p) base) (r := ()) health fetch (.basic (.direct _)) rfl
      (by rw [show Calls.callPush u = Calls.callPush s by unfold Calls.callPush; rw [stack]]
          exact push) (.nil _)
  rw [Calls.call_effect _ _ _ atCall health can] at edge
  have logPc : u.rip = s.rip + BitVec.ofNat 64 (size products) := pos
  have same : Calls.callPush u = Calls.callPush s := by
    unfold Calls.callPush u
    rw [stack]
  rw [same,logPc] at edge
  refine ⟨path.append edge,rfl,?_,?_,?_,?_,?_,health⟩
  all_goals simp (config := {decide := true}) [launch,Calls.entered,PointArgs.sp,Regs.get_set_ne,
    mem,stack,inp,count,dest]

#print axioms run
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.WeightArgs
