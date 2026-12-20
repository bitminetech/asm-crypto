import Proofs.KzgVerifyBlobKzgProofBatch.X86CalcTrace
import Proofs.KzgVerifyBlobKzgProofBatch.X86Shift
import Proofs.KzgCellChallenge.X86Replay

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 40000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Calculate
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

def launch (eval : Bool) (p : Placement) (base : Val) (s : Cpu) :=
  Calls.entered p (call eval) base (execute (ops eval) s)

def fullLog (eval : Bool) (p : Placement) (s : Cpu) :=
  eventsFor (ops eval) s ++ [(s.rip + size eval,Calls.call p (call eval),Calls.callPush s)]

theorem run (eval adx : Bool) {p : Placement} (base : Val) (s : Cpu) (rights : Authority)
    (placed : p ∈ Calls.profiles adx) (pc : s.rip = base + BitVec.ofNat 64 (offset eval))
    (image : loaded (Calls.bytes adx p) base s) (text : CodeAuthority (Calls.bytes adx p) base rights)
    (live : s.ms = none) (ready : Ready rights s (ops eval))
    (can : canonical (target p (call eval) base) = true)
    (push : PermittedAccesses rights (execute (ops eval) s) (Calls.call p (call eval)) (Calls.callPush s)) :
    let t := launch eval p base s
    LinkedReplay (family (Calls.bytes adx p) base) rights s (fullLog eval p s) t ∧
    t.rip = target p (call eval) base ∧ PointArgs.sp t = PointArgs.sp s - 8#64 ∧
    t.regs.get .rdi = arg0 eval s ∧ t.regs.get .rsi = arg1 eval s ∧
    t.regs.get .rdx = arg2 s ∧ t.regs.get .rcx = arg3 eval s ∧
    t.mem = (s.mem.writeSize .q (arg2 s) (capacity eval)).writeSize .q (PointArgs.sp s - 8#64)
      (link 5 (call eval) base) ∧ t.ms = none := by
  obtain ⟨_,front,_,obs⟩ := replay_sequence (linked eval adx placed).1 pc text image ready
  rw [obs] at front
  let u := execute (ops eval) s
  have path : LinkedReplay (family (Calls.bytes adx p) base) rights s (eventsFor (ops eval) s) u := front
  obtain ⟨inp,count,out,dst,pos,stack,mem,health⟩ := effect eval s live
  have atCall : u.rip = base + BitVec.ofNat 64 (call eval).1 := by
    unfold u
    rw [pos,pc,BitVec.add_assoc]
    cases eval <;> rfl
  obtain ⟨fit,ok⟩ := extract (Calls.all_sites adx) placed (linked eval adx placed).2
  have dec : Crypto.X86_64.FieldReplay.decodeAt decodeChunk (Calls.bytes adx p)
      (call eval).1 = some (Calls.call p (call eval)) := of_decide_eq_true ok
  have fetch := fetch_loaded (path.keeps_code text image) atCall fit dec
  have edge : LinkedReplay (family (Calls.bytes adx p) base) rights u
      [(u.rip,Calls.call p (call eval),Calls.callPush u)] (step (Calls.call p (call eval)) u) :=
    .step (family := family (Calls.bytes adx p) base) (r := ()) health fetch (.basic (.direct _)) rfl
      (by rw [show Calls.callPush u = Calls.callPush s by unfold Calls.callPush; rw [stack]]
          exact push) (.nil _)
  rw [Calls.call_effect _ _ _ atCall health can] at edge
  have logPc : u.rip = s.rip + size eval := pos
  have same : Calls.callPush u = Calls.callPush s := by
    unfold Calls.callPush u
    rw [stack]
  rw [same,logPc] at edge
  refine ⟨path.append edge,rfl,?_,?_,?_,?_,?_,?_,health⟩
  all_goals simp (config := {decide := true}) [launch,Calls.entered,PointArgs.sp,Regs.get_set_ne,
    mem,stack,inp,out,count,dst]

#print axioms run
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Calculate
