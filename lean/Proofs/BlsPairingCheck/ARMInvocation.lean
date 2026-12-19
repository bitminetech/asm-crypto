import Proofs.BlsPairingCheck.ARMSerial
import Proofs.BlsPairingCheck.Protection
import Proofs.KzgFrPow.ARMFPCR
import Proofs.BlsFp2SignBit.ARMTransport

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.Baseline
open Crypto.BlsPairingCheck.Image
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (InstructionObservation observedAccessEvent BorrowEnvironment ModeledCPUABI)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment lift_schedule)
local notation "Machine" => Crypto.ARM64.CallFrame.State

structure Call (base : Word) where
  cpu : Arm64.State
  xs : List Pair
  sc : BorrowScope
  protection : Protection (buffers cpu) (stack cpu) sc
  entry : Begin cpu
  input : Inputs cpu (buffers cpu) xs
  fpcr : BitVec 32
  perm : ScopedPermissions sc cpu.mem
  pc : cpu.pc = base
  aligned : base.toNat % 4 = 0
  codeFits : (⟨base,byteLength arm64Instructions⟩ : Region).Valid

variable {base : Word}

abbrev Call.Environment (p : Call base) := BorrowEnvironment p.sc (fun _ => True)

def Call.Run (p : Call base) (env : p.Environment) (e : List InstructionObservation) (out : Machine) : Prop :=
  FramedSchedule (programAt base) env modelStep (modelEnvironment env) 0 ⟨p.cpu,p.fpcr⟩ e out

def Allowed (sc : BorrowScope) (e : List InstructionObservation) :=
  ∀ a ∈ e, CallAccess sc (observedAccessEvent a)

structure Call.Result (p : Call base) (out : Machine) : Prop where
  published : Published (buffers p.cpu) (stack p.cpu) p.sc p.cpu.mem out.cpu.mem p.xs
  abi : ModeledCPUABI p.cpu out.cpu
  fpcr : out.fpcr = p.fpcr
  returned : out.cpu.pc = p.cpu.readReg64 .lr
  live : out.cpu.status = .Running

noncomputable def Call.bound (p : Call base) := instructionBound (buffers p.cpu).count

def Call.Same (p q : Call base) : Prop := SamePublic p.cpu q.cpu ∧ p.xs = q.xs

theorem Call.realize (p : Call base) (env : p.Environment) {s : Arm64.State} {e : List InstructionObservation}
    (run : Path p.cpu.pc p.cpu e s) (value : Outcome p.cpu s p.xs) :
    ∃ out, p.Run env e out ∧ p.Result out ∧ Allowed p.sc e := by
  rw [p.pc] at run
  have access := run.borrowed_accesses p.perm
  obtain ⟨out,walk,regs,cells⟩ := run.scheduled_owned env access 0 p.cpu rfl (fun _ _ => rfl)
  refine ⟨⟨out,p.fpcr⟩,lift_schedule walk p.fpcr,⟨?_,Crypto.BlsFp2SignBit.ARM64.transport_abi value.abi rfl regs,rfl,
    (congrArg Arm64.State.pc regs).symm.trans value.link,
    (congrArg Arm64.State.status regs).symm.trans value.live⟩,access⟩
  exact p.protection.publish p.entry.access.frame p.input.data.input value.value value.frame cells

theorem Call.paired (p q : Call base) (x : p.Environment) (y : q.Environment) (same : p.Same q) :
    ∃ a b e, List.length e ≤ p.bound ∧ p.Run x e a ∧ q.Run y e b ∧
      p.Result a ∧ q.Result b ∧ Allowed p.sc e ∧ Allowed q.sc e := by
  have input := q.input
  rw [← same.2] at input
  obtain ⟨u,v,e,n,first,last,left,right⟩ := serial p.entry q.entry same.1 p.input input
  rw [same.2] at right
  obtain ⟨o,run,res,access⟩ := p.realize x first left
  obtain ⟨t,path,ok,held⟩ := q.realize y last right
  exact ⟨o,t,e,n,run,path,res,ok,access,held⟩

#print axioms Call.realize
#print axioms Call.paired

end Crypto.BlsPairingCheck.ARM64
