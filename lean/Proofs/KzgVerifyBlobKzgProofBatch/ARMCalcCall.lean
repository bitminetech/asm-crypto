import Proofs.KzgVerifyBlobKzgProofBatch.ARMCalcOps
import Proofs.KzgVerifyBlobKzgProofBatch.ARMCalcTrace

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 24000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calculate
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Arm64 Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt)


open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.ARM64.Linked (LinkedExecution)

def access (eval : Bool) (pc : BitVec 64) : List DataAccess :=
  if eval then [] else [⟨false,pc + 18200#64,8⟩]

def event (eval : Bool) (s : State) : InstructionObservation :=
  ⟨s.pc,s.pc + 4#64,s.sp,s.sp,access eval s.pc⟩

structure AmountStep (eval : Bool) (p : Placement) (base : BitVec 64)
    (s : State) (e : InstructionObservation) (t : State) : Prop where
  live : s.status = .Running
  linked : (Calls.program p base).fetch s.pc = some (amount eval)
  fetched : (Calls.program p base).fetchMem s.mem s.pc = some (amount eval)
  literal : Literal eval s
  effect : t = execInstWithSvc noSyscalls (amount eval) s
  event : e = ⟨s.pc,t.pc,s.sp,t.sp,access eval s.pc⟩
  allowed : ∀ a ∈ e.accesses, a.Allowed s.mem

def middle (eval : Bool) (s : State) := runDecoded (headOps eval) s
def prepared (eval : Bool) (s : State) := sized eval (middle eval s)
def launch (eval : Bool) (p : Placement) (base : BitVec 64) (s : State) :=
  Calls.entered p (call eval) base (stored (prepared eval s))

structure Path (eval : Bool) (p : Placement) (base : BitVec 64) (s : State)
    (front : List InstructionObservation) (e : InstructionObservation)
    (last : List InstructionObservation) (t : State) : Prop where
  args : LinkedExecution (fun _ : Unit => Calls.program p base) s front (middle eval s)
  size : AmountStep eval p base (middle eval s) e (prepared eval s)
  edge : LinkedExecution (fun _ : Unit => Calls.program p base) (prepared eval s) last t

theorem run (eval : Bool) {p : Placement} (base : BitVec 64) (s : State)
    (profile : p ∈ arm64ShaCalls) (pc : s.pc = base + BitVec.ofNat 64 (offset eval))
    (code : (Calls.program p base).CodeLoaded s.mem) (live : s.status = .Running)
    (read : Granted eval s) (literal : Literal eval (middle eval s))
    (write : s.mem.canWrite (arg2 s) 8 = true)
    (after : (Calls.program p base).CodeLoaded (s.mem.write64 (arg2 s) (capacity eval))) :
    let t := launch eval p base s
    Path eval p base s (decodedEvents (headOps eval) s) (event eval (middle eval s))
      ([⟨s.pc+28#64,s.pc+32#64,s.sp,s.sp,[⟨true,arg2 s,8⟩]⟩] ++ Calls.callLog p (call eval) base s.sp) t ∧
    t.pc = target p (call eval) base ∧ t.readReg64 .lr = link 4 (call eval) base ∧
    t.readReg64 .x0 = arg0 eval s ∧ t.readReg64 .x1 = arg1 eval s ∧ t.readReg64 .x2 = arg2 s ∧
    t.readReg64 .x3 = arg3 eval s ∧ t.sp = s.sp ∧ t.mem = s.mem.write64 (arg2 s) (capacity eval) ∧
    t.status = .Running := by
  obtain ⟨ok,member⟩ := linked eval profile
  simp only [checked,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨head,dec⟩,tail⟩ := ok
  obtain ⟨inp,count,out,dst,pos,sp,mem,health⟩ := effect eval s read
  have front := PointArgs.sequence head pc code (health.trans live)
  let u := middle eval s
  let v := prepared eval s
  have atImm : u.pc = base + BitVec.ofNat 64 (offset eval + 24) := by
    unfold u middle
    rw [pos,pc,BitVec.add_assoc,BitVec.ofNat_add]
  have loaded : (Calls.program p base).CodeLoaded u.mem := by unfold u middle; rw [mem]; exact code
  have found : (Calls.program p base).fetch u.pc = some (amount eval) := by
    have fit : offset eval + 24 < 2^64 := by cases eval <;> decide
    change (((Calls.program p base).readWordOff (u.pc - base).toNat).bind Arm64.decode) = _
    rw [atImm,address_delta,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit]
    exact dec
  have amt : AmountStep eval p base u (event eval u) v := by
    refine ⟨health.trans live,found,loaded_fetch_of_fetch loaded found,literal,
      (amount_effect eval u literal).symm,rfl,?_⟩
    cases eval <;> simp [event,access,DataAccess.Allowed]
    exact (literal rfl).1
  have val : v.readReg64 .x2 = arg2 s := out
  have bytes : (stored v).mem = s.mem.write64 (arg2 s) (capacity eval) := by
    change v.mem.write64 (v.readReg64 .x2) (v.readReg64 .x9) = _
    rw [val,show v.mem = s.mem from mem,show v.readReg64 .x9 = capacity eval from rfl]
  have moved : v.pc = s.pc + 28#64 := by
    change (runDecoded (headOps eval) s).pc + 4#64 = _
    rw [pos,BitVec.add_assoc]
    rfl
  have atStore : v.pc = base + BitVec.ofNat 64 (offset eval + 28) := by
    rw [moved,pc,BitVec.add_assoc,BitVec.ofNat_add]
  have atCall : (stored v).pc = base + BitVec.ofNat 64 (call eval).1 := by
    change v.pc + 4#64 = _
    rw [moved,pc,BitVec.add_assoc,BitVec.add_assoc]
    cases eval <;> rfl
  obtain ⟨value,log⟩ := store_effect v (by rw [val,show v.mem = s.mem from mem];exact write)
  have store := PointArgs.sequence tail atStore loaded (by rw [value]; exact health.trans live)
  rw [value,log,val,moved,show v.sp = s.sp from sp,BitVec.add_assoc] at store
  have edge := Calls.call_replay _ profile member atCall (by rw [bytes];exact after) (health.trans live)
  rw [show (stored v).sp = s.sp from sp] at edge
  exact ⟨⟨front,amt,store.append edge⟩,rfl,rfl,inp,count,out,dst,sp,bytes,health.trans live⟩

#print axioms run

end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calculate
