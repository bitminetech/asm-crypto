import Proofs.KzgVerifyBlobKzgProofBatch.ARMEncodeArgs


set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 40000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.EncodeArgs
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Arm64 Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine checkStraightLine_permitted fragment_replay routineImage)
open Calls (program)

def launch (y : Bool) (p : Placement) (base : BitVec 64) (s : State) :=
  Calls.entered p (call y) base (runDecoded (ops y) s)

def log (y : Bool) (p : Placement) (base : BitVec 64) (s : State) :=
  decodedEvents (ops y) s ++ Calls.callLog p (call y) base s.sp

theorem run (y : Bool) {p : Placement} (base : BitVec 64) (s : State)
    (placed : p ∈ arm64ShaCalls) (pc : s.pc = base + BitVec.ofNat 64 (offset y))
    (image : (program p base).CodeLoaded s.mem) (live : s.status = .Running) (read : Granted y s) :
    let t := launch y p base s
    LinkedExecution (fun _ : Unit => program p base) s (log y p base s) t ∧
    t.pc = target p (call y) base ∧ t.readReg64 .lr = link 4 (call y) base ∧
    t.readReg64 .x0 = arg0 y s ∧ t.readReg64 .x1 = arg1 y s ∧
    t.sp = s.sp ∧ t.mem = s.mem ∧ t.status = .Running := by
  obtain ⟨ok,member⟩ := linked y placed
  obtain ⟨inp,out,pos,sp,mem,health⟩ := effect y s read
  have front := PointArgs.sequence ok pc image (health.trans live)
  have atCall : (runDecoded (ops y) s).pc = base + BitVec.ofNat 64 (call y).1 := by
    rw [pos,pc,BitVec.add_assoc,← BitVec.ofNat_add]
    rfl
  have edge := Calls.call_replay _ placed member atCall (by rw [mem];exact image) (health.trans live)
  rw [sp] at edge
  exact ⟨front.append edge,rfl,rfl,inp,out,sp,mem,health.trans live⟩

#print axioms run
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.EncodeArgs
