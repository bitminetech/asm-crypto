import Proofs.KzgVerifyBlobKzgProofBatch.ARMLinearState


set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 1500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.LinearArgs
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Arm64 Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine checkStraightLine_permitted fragment_replay routineImage)
open Calls (program)

def launch (l : Linear) (p : Placement) (base : BitVec 64) (s : State) :=
  Calls.entered p (call l) base (runDecoded (ops l) s)

def log (l : Linear) (p : Placement) (base : BitVec 64) (s : State) :=
  decodedEvents (ops l) s ++ Calls.callLog p (call l) base s.sp


open Crypto.Baseline (Region)
open Crypto.Kzg.G1Lincomb.ARM64 (request)

theorem request_entered (s : State) (l : Linear) (p : Placement) (base : BitVec 64) (n : Nat) :
    request (Calls.entered p (call l) base s) n (37160 + 32*n) = request s n (37160 + 32*n) := by
  simp (config := {decide := true}) [request,Calls.entered,State.setPC,State.readReg64,State.writeReg64,RegFile.read,RegFile.write]

theorem Layout.launch_args {l : Linear} {r : Region} {n : Nat} {s : State} (h : Layout l r n s)
    (p : Placement) (base : BitVec 64) (read : Read l s) (write : Store (runDecoded (fetch l) s)) :
    request (launch l p base s) n (37160 + 32*n) = l.request r n :=
  (request_entered (runDecoded (ops l) s) l p base n).trans (h.args read write)

theorem jump (s : State) (p : Placement) (base : BitVec 64) (l : Linear) :
    let t := Calls.entered p (call l) base s
    t.pc = target p (call l) base ∧ t.readReg64 .lr = link 4 (call l) base ∧
    t.sp = s.sp ∧ t.mem = s.mem ∧ t.status = s.status := by
  simp (config := {decide := true}) [Calls.entered,State.setPC,State.readReg64,State.writeReg64,RegFile.read,RegFile.write]

#print axioms jump

theorem run (l : Linear) {p : Placement} (base : BitVec 64) (s : State)
    (placed : p ∈ arm64ShaCalls) (pc : s.pc = base + BitVec.ofNat 64 (offset l))
    (image : (program p base).CodeLoaded s.mem) (live : s.status = .Running) (read : Read l s) (write : Store (runDecoded (fetch l) s))
    (after : (program p base).CodeLoaded (written s)) :
    let t := launch l p base s
    LinkedExecution (fun _ : Unit => program p base) s (log l p base s) t ∧
    t.pc = target p (call l) base ∧ t.readReg64 .lr = link 4 (call l) base ∧
    t.sp = s.sp ∧ t.mem = written s ∧ t.status = .Running := by
  obtain ⟨ok,member⟩ := linked l placed
  obtain ⟨_,_,_,_,_,pos,sp,mem,health⟩ := effect l s read write
  have front := PointArgs.sequence ok pc image (health.trans live)
  have atCall : (runDecoded (ops l) s).pc = base + BitVec.ofNat 64 (call l).1 := by
    rw [pos,pc,BitVec.add_assoc]
    cases l <;> rfl
  have edge := Calls.call_replay _ placed member atCall (by rw [mem];exact after) (health.trans live)
  rw [sp] at edge
  obtain ⟨place,link,k,m,st⟩ := jump (runDecoded (ops l) s) p base l
  exact ⟨front.append edge,place,link,k.trans sp,m.trans mem,st.trans (health.trans live)⟩

#print axioms request_entered
#print axioms Layout.launch_args
#print axioms run
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.LinearArgs
