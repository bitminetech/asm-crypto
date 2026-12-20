import Proofs.KzgVerifyBlobKzgProofBatch.ARMPointSetupArgs


set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 40000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointSetup
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Arm64 Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine checkStraightLine_permitted fragment_replay routineImage)
open Calls (program)

def launch (kind : Kind) (p : Placement) (base : BitVec 64) (s : State) :=
  Calls.entered p (call kind) base (runDecoded (ops kind) s)

def log (kind : Kind) (p : Placement) (base : BitVec 64) (s : State) :=
  decodedEvents (ops kind) s ++ Calls.callLog p (call kind) base s.sp

theorem run (kind : Kind) {p : Placement} (base : BitVec 64) (s : State)
    (placed : p ∈ arm64ShaCalls) (pc : s.pc = base + BitVec.ofNat 64 (offset kind))
    (image : (program p base).CodeLoaded s.mem) (live : s.status = .Running) (read : Granted kind s) :
    let t := launch kind p base s
    LinkedExecution (fun _ : Unit => program p base) s (log kind p base s) t ∧
    t.pc = target p (call kind) base ∧ t.readReg64 .lr = link 4 (call kind) base ∧
    t.readReg64 .x0 = arg0 kind s ∧ t.readReg64 .x1 = arg1 kind s ∧
    t.readReg64 .x2 = arg2 kind s ∧
    t.sp = s.sp ∧ t.mem = s.mem ∧ t.status = .Running := by
  obtain ⟨ok,member⟩ := linked kind placed
  obtain ⟨inp,out,dest,pos,sp,mem,health⟩ := effect kind s read
  have front := PointArgs.sequence ok pc image (health.trans live)
  have atCall : (runDecoded (ops kind) s).pc = base + BitVec.ofNat 64 (call kind).1 := by
    rw [pos,pc,BitVec.add_assoc,← BitVec.ofNat_add]
    cases kind <;> rfl
  have edge := Calls.call_replay _ placed member atCall (by rw [mem];exact image) (health.trans live)
  rw [sp] at edge
  exact ⟨front.append edge,rfl,rfl,inp,out,dest,sp,mem,health.trans live⟩

#print axioms run
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointSetup
