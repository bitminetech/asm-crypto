import Proofs.BlsG2Mul.ARMChildSteps

set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 2800000

namespace Crypto.BlsG2Mul.ARM64
open Arm64 (State)
open Crypto.Poly1305 (Word)
open Crypto.HMACSHA256.ARM64 (decodedEvents_length)
open EthLib.Cryptography.Bls (G2)

structure Same (s t : State) : Prop where
  stack : s.sp = t.sp
  src : point s = point t
  key : scalar s = scalar t
  dst : output s = output t
  link : s.readReg64 .lr = t.readReg64 .lr

theorem Same.addr {s t : State} (same : Same s t) (p : Slot) : p.addr s = p.addr t := by
  cases p <;> simp only [Slot.addr,work,same.stack,same.dst]

variable {base : Word} {c d : Invocation base} {s t u v : State} {e f : Trace} {q r q' r' : G2} {k : Child}

def doubleSteps : Nat := Child.double.args.length+1+BlsG2Double.ARM64.stepsBound
def addSteps (k : Child) : Nat := k.args.length+1+BlsG2Add.ARM64.stepsBound

theorem DoubleStep.length (h : DoubleStep c s t q e) : e.length = doubleSteps := by
  obtain ⟨_,_,run,rfl⟩ := h.route
  simp only [doubleSteps,Child.events,List.length_append,List.length_singleton,decodedEvents_length,double_count run]

theorem AddStep.length (h : AddStep c k s t q r e) : e.length = addSteps k := by
  obtain ⟨_,_,run,rfl⟩ := h.route
  simp only [addSteps,Child.events,List.length_append,List.length_singleton,decodedEvents_length,add_count run]

theorem Child.link_eq (j : Child) (pc : s.pc = u.pc) :
    (j.entered s).readReg64 .lr = (j.entered u).readReg64 .lr := by
  let b := s.pc - BitVec.ofNat 64 j.argumentOffset
  have h : s.pc = b + BitVec.ofNat 64 j.argumentOffset := (BitVec.sub_add_cancel _ _).symm
  exact (j.prepared h).link.trans (j.prepared (pc.symm.trans h)).link.symm

theorem DoubleStep.events (h : DoubleStep c s t q e) (j : DoubleStep d u v q' f)
    (same : Same c.cpu d.cpu) (pc : s.pc = u.pc) (sp : s.sp = u.sp) : e = f := by
  obtain ⟨a,_,path,rfl⟩ := h.route
  obtain ⟨b,_,walk,rfl⟩ := j.route
  apply congrArg₂ (· ++ ·) (Child.double.events_public pc sp)
  exact double_public path walk ⟨a.target.trans ((same.addr _).trans b.target.symm),
    a.left.trans ((same.addr _).trans b.left.symm),a.sp.trans ((same.addr .acc).trans b.sp.symm),Child.double.link_eq pc⟩

theorem AddStep.events (h : AddStep c k s t q r e) (j : AddStep d k u v q' r' f)
    (same : Same c.cpu d.cpu) (pc : s.pc = u.pc) (sp : s.sp = u.sp) : e = f := by
  obtain ⟨a,_,path,rfl⟩ := h.route
  obtain ⟨b,_,walk,rfl⟩ := j.route
  apply congrArg₂ (· ++ ·) (k.events_public pc sp)
  exact add_public path walk ⟨a.left.trans ((same.addr _).trans b.left.symm),
    a.right.trans ((same.addr _).trans b.right.symm),a.target.trans ((same.addr _).trans b.target.symm),
    a.sp.trans ((same.addr .acc).trans b.sp.symm),k.link_eq pc⟩

#print axioms DoubleStep.events
#print axioms AddStep.events
end Crypto.BlsG2Mul.ARM64
