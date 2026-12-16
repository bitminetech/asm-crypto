import Proofs.BlsG2Mul.RISCVStandardChildSteps

set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 2800000

namespace Crypto.BlsG2Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305 (Word)
open Crypto.X25519.Invert.RISCV64 (Op observations execute scalar)
open EthLib.Cryptography.Bls (G2)

structure Same (s t : CPU) : Prop where
  pc : s.pc = t.pc
  stack : s.reg 2 = t.reg 2
  src : point s = point t
  key : scalarPtr s = scalarPtr t
  dst : output s = output t
  link : s.reg 1 = t.reg 1

theorem Same.addr {s t : CPU} (same : Same s t) (p : Slot) : p.addr s = p.addr t := by
  cases p <;> simp only [Slot.addr,work,same.stack,same.dst]

variable {base : Word} {c d : Invocation base} {s t u v : CPU} {e f : Trace} {q r q' r' : G2} {k : Child}

theorem final_setup_public {s t : CPU} (pc : s.pc = t.pc) :
    observations finalArgs s = observations finalArgs t := by
  simp (config := {decide := true}) [final_exact, observations, Op.accesses, Op.step, scalar,
    Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance, pc]


theorem Child.events_public (k : Child) (pc : s.pc = u.pc) : k.events s = k.events u := by
  unfold Child.events
  apply congrArg₂ (· ++ ·)
  · cases k
    · exact double_setup_public pc
    · exact add_setup_public pc
    · exact final_setup_public pc
  · apply linked_call_public
    cases k
    · exact (double_effect s).2.2.2.2.trans ((congrArg (· + 4#64) pc).trans (double_effect u).2.2.2.2.symm)
    · exact (add_effect s).2.2.2.2.2.trans ((congrArg (· + 6#64) pc).trans (add_effect u).2.2.2.2.2.symm)
    · exact (final_effect s).2.2.2.2.2.trans ((congrArg (· + 6#64) pc).trans (final_effect u).2.2.2.2.2.symm)

theorem observations_count (ops : List Op) (s : CPU) : (observations ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons i tail ih => simp only [observations, List.length_cons, ih]

def doubleSteps : Nat := Child.double.args.length+1+BlsG2Double.RISCV64.traceBound
def addSteps (k : Child) : Nat := k.args.length+1+BlsG2Add.RISCV64.traceBound

theorem DoubleStep.length (h : DoubleStep c s t q e) : e.length = doubleSteps := by
  obtain ⟨_,_,_,run,rfl⟩ := h.route
  simp only [doubleSteps,Child.events,List.length_append,observations_count,List.length_cons,List.length_nil,
    double_count run]

theorem AddStep.length (h : AddStep c k s t q r e) : e.length = addSteps k := by
  obtain ⟨_,_,_,_,run,rfl⟩ := h.route
  simp only [addSteps,Child.events,List.length_append,observations_count,List.length_cons,List.length_nil,
    add_count run]

theorem DoubleStep.events (h : DoubleStep c s t q e) (j : DoubleStep d u v q' f)
    (same : Same c.cpu d.cpu) (pc : s.pc = u.pc) : e = f := by
  obtain ⟨a,_,pa,path,rfl⟩ := h.route
  obtain ⟨b,_,pb,walk,rfl⟩ := j.route
  apply congrArg₂ (· ++ ·) (Child.double.events_public pc)
  exact double_public path walk same.pc ⟨a.pc.trans ((congrArg doubleBase same.pc).trans b.pc.symm),
    a.sp.trans ((same.addr .acc).trans b.sp.symm),a.left.trans ((same.addr _).trans b.left.symm),
    a.target.trans ((same.addr _).trans b.target.symm),
    pa.link.trans ((congrArg (· + _) same.pc).trans pb.link.symm)⟩

theorem AddStep.events (h : AddStep c k s t q r e) (j : AddStep d k u v q' r' f)
    (same : Same c.cpu d.cpu) (pc : s.pc = u.pc) : e = f := by
  obtain ⟨a,_,pa,ra,path,rfl⟩ := h.route
  obtain ⟨b,_,pb,rb,walk,rfl⟩ := j.route
  have rhs : k.second c.cpu = k.second d.cpu := by
    simp only [Child.second, same.addr, infinityRegion, same.pc]
  apply congrArg₂ (· ++ ·) (k.events_public pc)
  exact add_public path walk same.pc ⟨a.pc.trans ((congrArg addBase same.pc).trans b.pc.symm),
    a.sp.trans ((same.addr .acc).trans b.sp.symm),a.left.trans ((same.addr _).trans b.left.symm),
    ra.trans (rhs.trans rb.symm),a.target.trans ((same.addr _).trans b.target.symm),
    pa.link.trans ((congrArg (· + _) same.pc).trans pb.link.symm)⟩

#print axioms DoubleStep.events
#print axioms AddStep.events
end Crypto.BlsG2Mul.Standard.RISCV64
