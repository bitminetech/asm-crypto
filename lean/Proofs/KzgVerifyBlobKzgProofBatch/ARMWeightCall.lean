import Proofs.KzgVerifyBlobKzgProofBatch.ARMWeightArgs


set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 40000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.WeightArgs
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Arm64 Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine checkStraightLine_permitted fragment_replay routineImage)
open Calls (program)

def launch (products : Bool) (p : Placement) (base : BitVec 64) (s : State) :=
  Calls.entered p (call products) base (runDecoded (ops products) s)

def log (products : Bool) (p : Placement) (base : BitVec 64) (s : State) :=
  decodedEvents (ops products) s ++ Calls.callLog p (call products) base s.sp

theorem run (products : Bool) {p : Placement} (base : BitVec 64) (s : State)
    (placed : p ∈ arm64ShaCalls) (pc : s.pc = base + BitVec.ofNat 64 (offset products))
    (image : (program p base).CodeLoaded s.mem) (live : s.status = .Running) (read : Granted products s) :
    let t := launch products p base s
    LinkedExecution (fun _ : Unit => program p base) s (log products p base s) t ∧
    t.pc = target p (call products) base ∧ t.readReg64 .lr = link 4 (call products) base ∧
    t.readReg64 .x0 = arg0 products s ∧ t.readReg64 .x1 = arg1 products s ∧
    t.readReg64 .x2 = arg2 products s ∧
    t.sp = s.sp ∧ t.mem = s.mem ∧ t.status = .Running := by
  obtain ⟨ok,member⟩ := linked products placed
  obtain ⟨inp,out,dest,pos,sp,mem,health⟩ := effect products s read
  have front := PointArgs.sequence ok pc image (health.trans live)
  have atCall : (runDecoded (ops products) s).pc = base + BitVec.ofNat 64 (call products).1 := by
    rw [pos,pc,BitVec.add_assoc,← BitVec.ofNat_add]
    cases products <;> rfl
  have edge := Calls.call_replay _ placed member atCall (by rw [mem];exact image) (health.trans live)
  rw [sp] at edge
  exact ⟨front.append edge,rfl,rfl,inp,out,dest,sp,mem,health.trans live⟩

#print axioms run
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.WeightArgs
