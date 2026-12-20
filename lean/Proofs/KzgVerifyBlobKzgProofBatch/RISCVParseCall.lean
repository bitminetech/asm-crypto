import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPointCall
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVParseArgs

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 24000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Parse
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Keccak256 (CodeLoaded)
open Crypto.AES128CTR.RISCV64 (Op observations)
open Crypto.Poly1305.RISCV64 (execute CodeGrants)
open PointArgs (Path PureSteps sequence)

private theorem pure_ops (s : CPU) :
    PureSteps (ops.map Op.core) s := by
  open Crypto.BlsXmd.RISCV64 Crypto.Poly1305.RISCV64 in
    simp (config := {decide := true}) [PureSteps,ops,mov,add,ins,lift,
      Crypto.AES128CTR.RISCV64.Op.accesses,Crypto.AES128CTR.RISCV64.Op.width,
      Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
      Crypto.Poly1305.RISCV64.Op.width,Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.width,
      Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
      Crypto.HMACSHA256.RISCV64.Op.width,Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Op.accesses,Crypto.RISCV64.Instruction.step,CPU.advance,CPU.put]

private theorem events_core (xs : List Crypto.Poly1305.RISCV64.Op) (s : CPU) :
    observations (xs.map Op.core) s = Crypto.Poly1305.RISCV64.observations xs s := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,observations,Op.accesses,Op.step,ih,
      Crypto.Poly1305.RISCV64.observations]


def launch (p : Placement) (base : Addr) (s : CPU) :=
  Calls.entered p call base (execute ops s)

def log (s : CPU) :=
  Crypto.Poly1305.RISCV64.observations ops s ++ [[Access.fetch (execute ops s).pc 4]]

private theorem jump (p : Placement) (base : Addr) (s : CPU) :
    let t := Calls.entered p call base s
    t.pc = base - 5344#64 ∧ t.reg 1 = base + 218#64 ∧ t.reg 10 = s.reg 10 ∧
    t.reg 11 = s.reg 11 ∧ t.reg 12 = s.reg 12 ∧ t.reg 2 = s.reg 2 ∧ t.mem = s.mem := by
  simp (config := {decide := true}) [Calls.entered,call,target,delta,link,
    BitVec.sub_eq_add_neg,CPU.reg,CPU.put]

theorem run {p : Placement} (base : Addr) (s : CPU)
    (placed : p ∈ riscvShaCalls) (pc : s.pc = base + 198#64)
    (code : CodeLoaded (Calls.readCode s) base (Calls.bytes p)) (entry : CodeGrants (Calls.bytes p) base s) :
    let t := launch p base s
    Path p base s (log s) t ∧
    t.pc = base - 5344#64 ∧ t.reg 1 = base + 218#64 ∧
    t.reg 10 = (s.reg 24 <<< 17) + s.reg 18 ∧ t.reg 11 = base + 5080#64 ∧
    t.reg 12 = s.reg 21 ∧ t.reg 2 = s.reg 2 ∧ t.mem = s.mem := by
  have front := sequence (linked placed).1 (base := base) pc code entry (pure_ops s)
  rw [events_core,Crypto.AES128CTR.RISCV64.run_core] at front
  obtain ⟨inp,count,out,pos,sp,mem⟩ := effect s
  let u := execute ops s
  have atCall : u.pc = base + BitVec.ofNat 64 call.1 := by
    unfold u
    rw [pos,pc,BitVec.add_assoc]
    rfl
  have keep : Calls.readCode u = Calls.readCode s := by funext x; unfold Calls.readCode u; rw [mem]
  obtain ⟨fetch,grant,ev,step⟩ := Calls.call_replay u placed (linked placed).2 atCall
    (by rw [keep];exact code) ⟨entry.align,by unfold u;rw [mem];exact entry.executable⟩
  have last := Path.step fetch grant (.nil _)
  rw [step,ev] at last
  obtain ⟨dest,ret,a,b,c,stack,ram⟩ := jump p base u
  rw [pc,BitVec.add_assoc] at count
  exact ⟨front.append last,dest,ret,a.trans inp,b.trans count,c.trans out,stack.trans sp,ram.trans mem⟩

#print axioms run
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Parse
