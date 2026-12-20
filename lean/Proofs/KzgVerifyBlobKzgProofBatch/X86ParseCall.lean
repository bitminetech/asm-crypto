import Proofs.KzgVerifyBlobKzgProofBatch.X86ParseArgs
import Proofs.KzgVerifyBlobKzgProofBatch.X86Shift
import Proofs.KzgCellChallenge.X86Replay

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 40000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Parse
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

open Block (family checkSequence replay_sequence)

theorem checked (adx : Bool) {p : Placement} (placed : p ∈ Calls.profiles adx) :
    checkSequence (Calls.bytes adx p) 252 ops = true := by
  have all : (Calls.profiles adx).all (fun q => checkSequence (Calls.bytes adx q) 252 ops) = true := by
    cases adx <;> decide +kernel
  exact List.all_eq_true.mp all _ placed

def launch (p : Placement) (base : Val) (s : Cpu) :=
  Calls.entered p call base (execute ops s)

def fullLog (p : Placement) (s : Cpu) :=
  eventsFor ops s ++ [(s.rip + 22#64,Calls.call p call,Calls.callPush s)]

theorem run (adx : Bool) {p : Placement} (base : Val) (s : Cpu) (rights : Authority)
    (placed : p ∈ Calls.profiles adx) (pc : s.rip = base + 252#64)
    (image : loaded (Calls.bytes adx p) base s) (text : CodeAuthority (Calls.bytes adx p) base rights)
    (live : s.ms = none) (ready : Ready rights s ops)
    (can : canonical (target p call base) = true)
    (push : PermittedAccesses rights (execute ops s) (Calls.call p call) (Calls.callPush s)) :
    let t := launch p base s
    LinkedReplay (family (Calls.bytes adx p) base) rights s (fullLog p s) t ∧
    t.rip = base - 7968#64 ∧ PointArgs.sp t = PointArgs.sp s - 8#64 ∧
    t.regs.get .rdi = (index s <<< 17) + s.regs.get .rbp ∧
    t.regs.get .rsi = base + 8272#64 ∧ t.regs.get .rdx = s.regs.get .r14 ∧
    t.mem = s.mem.writeSize .q (PointArgs.sp s - 8#64) (base + 279#64) ∧ t.ms = none := by
  obtain ⟨_,front,_,obs⟩ := replay_sequence (checked adx placed) pc text image ready
  rw [obs] at front
  let u := execute ops s
  have path : LinkedReplay (family (Calls.bytes adx p) base) rights s (eventsFor ops s) u := front
  obtain ⟨inp,count,out,pos,stack,mem,health⟩ := effect s live
  rw [pc,BitVec.add_assoc] at count
  have atCall : u.rip = base + BitVec.ofNat 64 call.1 := by
    unfold u
    rw [pos,pc,BitVec.add_assoc]
    rfl
  obtain ⟨fit,ok⟩ := extract (Calls.all_sites adx) placed (linked adx placed).2.2.2
  have dec : Crypto.X86_64.FieldReplay.decodeAt decodeChunk (Calls.bytes adx p)
      call.1 = some (Calls.call p call) := of_decide_eq_true ok
  have fetch := fetch_loaded (path.keeps_code text image) atCall fit dec
  have edge : LinkedReplay (family (Calls.bytes adx p) base) rights u
      [(u.rip,Calls.call p call,Calls.callPush u)] (step (Calls.call p call) u) :=
    .step (family := family (Calls.bytes adx p) base) (r := ()) health fetch (.basic (.direct _)) rfl
      (by rw [show Calls.callPush u = Calls.callPush s by unfold Calls.callPush; rw [stack]]
          exact push) (.nil _)
  rw [Calls.call_effect _ _ _ atCall health can] at edge
  have logPc : u.rip = s.rip + 22#64 := pos
  have same : Calls.callPush u = Calls.callPush s := by
    unfold Calls.callPush u
    rw [stack]
  rw [same,logPc] at edge
  refine ⟨path.append edge,?_,?_,?_,?_,?_,?_,health⟩
  · rw [BitVec.sub_eq_add_neg]
    rfl
  all_goals simp (config := {decide := true}) [launch,Calls.entered,PointArgs.sp,Regs.get_set_ne,
    mem,show (execute ops s).regs.get .rsp = s.regs.get .rsp from stack,inp,out,count]
  all_goals rfl

#print axioms checked
#print axioms run
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Parse
