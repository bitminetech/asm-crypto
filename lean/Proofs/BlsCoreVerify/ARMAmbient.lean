import Proofs.BlsCoreVerify.ARMSerial
import Proofs.BlsHashToG2Point.ARMAmbient

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsCoreVerify.ARM64.Stages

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

inductive UnitImage where
  | origin (i : Image)
  | point (i : BlsHashToG2Point.ARM64.Stages.UnitImage)
  | parse (i : BlsG2Uncompress.ARM64.Image)
  | validate (i : BlsKeyValidatePoint.ARM64.ImageKind)
  | group (i : BlsG2InSubgroup.ARM64.Image)
  | negate (i : BlsG1Neg.ARM64Actual.Image)
  | pairing (i : BlsPairingCheck.ARM64.Piece)

def pairBase (base : Address) := base + BitVec.ofInt 64 CallSite.pair.delta

def image (base : Address) (c : Context) : UnitImage → Arm64.Program
  | .origin i => imageAt base i
  | .point i => BlsHashToG2Point.ARM64.Stages.image (hashBase base) c i
  | .parse i => BlsG2Uncompress.ARM64.imageAt (parserBase base) i
  | .validate i => BlsKeyValidatePoint.ARM64.imageAt (keyBase base) i
  | .group i => i.program (groupBase base)
  | .negate i => i.program (negBase base)
  | .pairing i => BlsPairingCheck.ARM64.programAt (pairBase base) i

variable {l : Layout} {base top : Address} {c : Context} {g : Grant l.hash c top}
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
    (h : Schedule (BlsHashToG2Point.ARM64.Stages.image (hashBase base) c)
      env c.image.fast c.sha modelStep (modelEnvironment env) tick before e after) :
    Schedule (image base c) env c.image.fast c.sha modelStep (modelEnvironment env) tick before e after := by
  induction h with
  | scalar r =>
    apply Schedule.scalar
    induction r with
    | nil => exact .nil _ _
    | @cons tick before mid out op routine tail allowed ambient live site fetch actual model safe _ ih =>
      refine @FramedSchedule.cons UnitImage (image base c) sc env modelStep (modelEnvironment env)
        tick before mid out op (.point routine) tail allowed ambient live ?_ ?_ actual model safe ih
      · simp only [image];exact site
      · simp only [image];exact fetch
  | sha2 speed eq => exact .sha2 speed eq
  | append _ _ left right => exact .append left right


theorem NegRun.linked (h : NegRun (negBase base) s e t) (c : Context) :
    LinkedExecution (image base c) s e t := by
  obtain ⟨r,rfl,_,_,_,path,rfl,rfl⟩ := h
  exact place .negate (fun _ => rfl) (Crypto.Kzg.G1Fft.ARM64.Session.Neg.arm_path path.linked)

theorem scalar_schedule (h : LinkedExecution (image base c) s e t) (perm : ScopedPermissions sc s.mem) :
    Realized base c env s e t ∧ t.mem.perm = s.mem.perm :=
  ⟨.native h (h.borrowed_accesses perm),funext h.keeps_permissions⟩

theorem Journey.realize (h : Journey base g msg dst s e t)
    (perm : ScopedPermissions sc s.mem) (inc : Includes sc c.sc) :
    Realized base c env s e t ∧ t.mem.perm = s.mem.perm := by
  induction h with
  | wrapper r => exact scalar_schedule (place .origin (fun _ => rfl) r) perm
  | parse r => exact scalar_schedule (place .parse (fun _ => rfl) r.run) perm
  | validate r => exact scalar_schedule (place .validate (fun _ => rfl) r) perm
  | group r => exact scalar_schedule (place .group (fun _ => rfl) r.run) perm
  | negate r => exact scalar_schedule (r.linked c) perm
  | hash start r out =>
    have child := r.realize (env := env) start perm inc
    refine ⟨?_,out.frame.access.perms⟩
    intro fp tick actual cpu cells
    obtain ⟨final,run,regs,mem,access⟩ := child fp tick actual cpu cells
    exact ⟨final,extend_worker run,regs,mem,access⟩
  | pairing pc r _ =>
    rw [pc] at r
    exact scalar_schedule (place .pairing (fun _ => rfl) r) perm
  | append _ _ ih jh =>
    obtain ⟨x,hx⟩ := ih perm
    obtain ⟨y,hy⟩ := jh (perm.transport (fun p => congrFun hx p))
    exact ⟨x.append y,hy.trans hx⟩

#print axioms place
#print axioms Realized.append
#print axioms Realized.native
#print axioms extend_worker
#print axioms NegRun.linked
#print axioms scalar_schedule
#print axioms Journey.realize

end Crypto.BlsCoreVerify.ARM64.Stages
