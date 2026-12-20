import Proofs.BlsCoreVerifyPoint.ARMAmbient
import Proofs.BlsFastAggregateVerifyCached.ARMSerial
import Proofs.BlsHashToG2Point.ARMAmbient

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsFastAggregateVerifyCached.ARM64.Stages

open Crypto.Baseline
open Crypto.ARM64.Imported (InstructionObservation CPUProjection SameCellsOn observedAccessEvent BorrowEnvironment)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.BlsXmd.ARM64 (Context)

local notation "CPU" => Arm64.State
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule HardwareFPCRFrames modelStep modelEnvironment lift_schedule)
open Crypto.HMACSHA256.ARM64 (acceleratedKeySHAEnvironment)
open Crypto.BlsXmd.ARM64 (Schedule)

open Crypto.BlsHashToG2Point (Input)
open Crypto.BlsHashToG2Point.ARM64 (Grant)
open Crypto.BlsHashToG2Point.ARM64.Stages (Includes Allowed)

def coreBase (base : Address) := base + BitVec.ofInt 64 CallSite.core.delta

inductive UnitImage where
  | validation (i : BlsKeyValidatePoint.ARM64.ImageKind)
  | addition (i : BlsG1AddAffine.ARM64.Image)
  | origin (i : Image)
  | core (i : BlsCoreVerifyPoint.ARM64.Stages.UnitImage)

def image (base : Address) (c : Context) : UnitImage → Arm64.Program
  | .validation i => BlsKeyValidatePoint.ARM64.imageAt (validator base) i
  | .addition i => i.program (adder base)
  | .origin i => imageAt base i
  | .core i => BlsCoreVerifyPoint.ARM64.Stages.image (coreBase base) c i

variable {l : Layout} {base top : Address} {c : Context} {g : l.fits → Grant l.hash c top}
  {msg : Input l.hash l.msg} {dst : Input l.hash EthLib.Cryptography.Bls.Signatures.DST} {s t u v a : CPU}
  {e f : List InstructionObservation} {sc : BorrowScope}

theorem place {α : Type} {localCode : α → Arm64.Program}
    (which : α → UnitImage) (eq : ∀ i, image base c (which i) = localCode i)
    (run : LinkedExecution localCode s e t) : LinkedExecution (image base c) s e t := by
  induction run with
  | nil a live => exact .nil a live
  | @step before out op im log allowed running pc fetch _ ih =>
    refine @LinkedExecution.step UnitImage (image base c)
      before out op (which im) log allowed running ?_ ?_ ih
    · rw [eq];exact pc
    · rw [eq];exact fetch

def Realized (base : Address) (c : Context) {sc : BorrowScope}
    (env : BorrowEnvironment sc (fun _ => True)) (s : CPU)
    (e : List InstructionObservation) (t : CPU) : Prop :=
  ∀ (fpcr : BitVec 32) (tick : Nat) (start : CPU),
    CPUProjection s = CPUProjection start → SameCellsOn sc.protected s.mem start.mem →
    ∃ final, Schedule (image base c) env c.image.fast c.sha modelStep (modelEnvironment env)
        tick ⟨start,fpcr⟩ e ⟨final,fpcr⟩ ∧
      CPUProjection t = CPUProjection final ∧ SameCellsOn sc.protected t.mem final.mem ∧
      Allowed sc e

variable {env : BorrowEnvironment sc (fun _ => True)}

theorem Realized.append (left : Realized base c env s e t) (right : Realized base c env t f u) :
    Realized base c env s (e ++ f) u := by
  intro fp tick actual cpu cells
  obtain ⟨mid,r1,c1,m1,a1⟩ := left fp tick actual cpu cells
  obtain ⟨final,r2,c2,m2,a2⟩ := right fp (tick+e.length) mid c1 m1
  refine ⟨final,.append r1 r2,c2,m2,?_⟩
  intro op hit
  exact (List.mem_append.mp hit).elim (a1 op) (a2 op)

theorem Realized.native (run : LinkedExecution (image base c) s e t) (access : Allowed sc e) :
    Realized base c env s e t := by
  intro fp tick start cpu cells
  obtain ⟨final,actual,regs,mem⟩ := run.scheduled_owned env access tick start cpu cells
  exact ⟨final,.scalar (lift_schedule actual fp),regs,mem,access⟩



theorem extend_worker {tick before after}
    (h : Schedule (BlsCoreVerifyPoint.ARM64.Stages.image (coreBase base) c)
      env c.image.fast c.sha modelStep (modelEnvironment env) tick before e after) :
    Schedule (image base c) env c.image.fast c.sha modelStep (modelEnvironment env) tick before e after := by
  induction h with
  | scalar r =>
    apply Schedule.scalar
    induction r with
    | nil => exact .nil _ _
    | @cons tick before mid out op routine tail allowed ambient live site fetch actual model safe _ ih =>
      refine @FramedSchedule.cons UnitImage (image base c) sc env modelStep (modelEnvironment env)
        tick before mid out op (.core routine) tail allowed ambient live ?_ ?_ actual model safe ih
      · simp only [image];exact site
      · simp only [image];exact fetch
  | sha2 speed eq => exact .sha2 speed eq
  | append _ _ left right => exact .append left right


theorem scalar_schedule (h : LinkedExecution (image base c) s e t) (perm : ScopedPermissions sc s.mem) :
    Realized base c env s e t ∧ t.mem.perm = s.mem.perm :=
  ⟨.native h (h.borrowed_accesses perm),funext h.keeps_permissions⟩

theorem Journey.realize (h : Journey base s e t)
    (perm : ScopedPermissions sc s.mem) :
    Realized base c env s e t ∧ t.mem.perm = s.mem.perm := by
  induction h with
  | wrapper r => exact scalar_schedule (place .origin (fun _ => rfl) r) perm
  | validate r => exact scalar_schedule (place .validation (fun _ => rfl) r) perm
  | add r => exact scalar_schedule (place .addition (fun _ => rfl) r) perm
  | append _ _ ih jh =>
    obtain ⟨x,hx⟩ := ih perm
    obtain ⟨y,hy⟩ := jh (perm.transport (fun p => congrFun hx p))
    exact ⟨x.append y,hy.trans hx⟩

theorem Full.realize (h : Full base g msg dst s e t)
    (perm : ScopedPermissions sc s.mem) (inc : Includes sc c.sc) :
    Realized base c env s e t ∧ t.mem.perm = s.mem.perm := by
  induction h with
  | outer r => exact r.realize perm
  | core _ _ path =>
    obtain ⟨child,keep⟩ := path.realize (env := env) perm inc
    refine ⟨?_,keep⟩
    intro fp tick actual cpu cells
    obtain ⟨final,run,regs,mem,access⟩ := child fp tick actual cpu cells
    exact ⟨final,extend_worker run,regs,mem,access⟩
  | append _ _ ih jh =>
    obtain ⟨x,hx⟩ := ih perm
    obtain ⟨y,hy⟩ := jh (perm.transport (fun p => congrFun hx p))
    exact ⟨x.append y,hy.trans hx⟩

#print axioms place
#print axioms Realized.append
#print axioms Realized.native
#print axioms extend_worker
#print axioms scalar_schedule
#print axioms Journey.realize
#print axioms Full.realize

end Crypto.BlsFastAggregateVerifyCached.ARM64.Stages
