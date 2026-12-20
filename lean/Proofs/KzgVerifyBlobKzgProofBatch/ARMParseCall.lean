import Proofs.KzgVerifyBlobKzgProofBatch.ARMPointCall
import Proofs.KzgVerifyBlobKzgProofBatch.ARMParseArgs

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 24000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Parse
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Arm64 Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
def launch (p : Placement) (base : BitVec 64) (s : State) :=
  Calls.entered p call base (runDecoded ops s)

def log (p : Placement) (base : BitVec 64) (s : State) :=
  decodedEvents ops s ++ Calls.callLog p call base s.sp

theorem run {p : Placement} (base : BitVec 64) (s : State)
    (placed : p ∈ arm64ShaCalls) (pc : s.pc = base + 252#64)
    (image : (Calls.program p base).CodeLoaded s.mem) (live : s.status = .Running) :
    let t := launch p base s
    LinkedExecution (fun _ : Unit => Calls.program p base) s (log p base s) t ∧
    t.pc = base - 6176#64 ∧ t.readReg64 .lr = base + 268#64 ∧
    t.readReg64 .x0 = s.readReg64 .x20 + (s.readReg64 .x26 <<< 17) ∧
    t.readReg64 .x1 = base + 7104#64 ∧ t.readReg64 .x2 = s.readReg64 .x23 ∧
    t.sp = s.sp ∧ t.mem = s.mem ∧ t.status = .Running := by
  obtain ⟨ok,member⟩ := linked placed
  obtain ⟨inp,count,out,pos,sp,mem,health⟩ := effect s
  have front := PointArgs.sequence ok (base := base) pc image (health.trans live)
  have atCall : (runDecoded ops s).pc = base + BitVec.ofNat 64 call.1 := by
    rw [pos,pc,BitVec.add_assoc]
    rfl
  have edge := Calls.call_replay _ placed member atCall (by rw [mem];exact image) (health.trans live)
  rw [sp] at edge
  rw [pc,BitVec.add_assoc] at count
  refine ⟨front.append edge,?_,rfl,inp,count,out,sp,mem,health.trans live⟩
  rw [BitVec.sub_eq_add_neg]
  rfl

#print axioms run
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Parse
