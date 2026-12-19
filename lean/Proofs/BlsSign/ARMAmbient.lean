import Proofs.BlsSign.ARMSerial
import Proofs.BlsHashToG2Point.ARMAmbient

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsSign.ARM64.Stages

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
  | parse
  | multiply (i : BlsG2Mul.ARM64.Image)
  | encode (i : BlsG2Compress.ARM64.Image)

def image (base : Address) (c : Context) : UnitImage → Arm64.Program
  | .origin i => imageAt base i
  | .point i => BlsHashToG2Point.ARM64.Stages.image (workerBase base) c i
  | .parse => BlsSecretKey.ARM64.image (parserBase base)
  | .multiply i => i.program (mulBase base)
  | .encode i => BlsG2Compress.ARM64.imageAt (compressBase base) i

variable {l : Layout} {base top : Address} {c : Context} {g : Grant l.child c top}
  {msg : Input l.child l.msg} {dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST} {s t u v a : CPU}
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



theorem Native.lift (h : Native base s e t) (c : Context) :
    LinkedExecution (image base c) s e t := by
  have allowed (b : Bool) :
      (BlsSecretKey.ARM64.path b).all Crypto.Poly1305.ARM64.localInstruction = true := by
    cases b <;> decide +kernel
  exact Crypto.ARM64.Linked.replay_linked (imageAt := image base c) (routine := UnitImage.parse)
    h (allowed _)

theorem Choice.linked (h : Choice base s e t) (c : Context) :
    LinkedExecution (image base c) s e t := by
  cases h with
  | run path branch =>
    cases path with
    | run front parser =>
      exact ((place .origin (fun _ => rfl) front).append (parser.lift c)).append
        (place .origin (fun _ => rfl) branch)

theorem MulHop.linked (h : MulHop base s e t) (c : Context) :
    LinkedExecution (image base c) s e t := by
  cases h with
  | run _ front child =>
    exact (place .origin (fun _ => rfl) front).append (place .multiply (fun _ => rfl) child.path)

theorem EncHop.linked (h : EncHop base s e t) (c : Context) :
    LinkedExecution (image base c) s e t := by
  cases h with
  | run front child =>
    exact (place .origin (fun _ => rfl) front).append (place .encode (fun _ => rfl) child.path)

theorem extend_worker {tick before after}
    (h : Schedule (BlsHashToG2Point.ARM64.Stages.image (workerBase base) c)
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

theorem Through.realize (h : Through base g msg dst t e s)
    (p : Initial l msg dst base g a) (d : Decided l msg base a t)
    (ok : BlsSkToPk.accepted (inputKey l a) = true) (fits : l.fits)
    (perm : ScopedPermissions sc t.mem) (inc : Includes sc c.sc) : Realized base c env t e s := by
  cases h with
  | run front point =>
    have first : LinkedExecution (image base c) _ _ _ := place .origin (fun _ => rfl) front
    have child := point.realize (env := env) ((p.setup fits).initial p.entry d ok fits)
      (perm.transport front.keeps_permissions) inc
    refine (Realized.native first (first.borrowed_accesses perm)).append ?_
    intro fp tick actual cpu cells
    obtain ⟨final,run,regs,mem,access⟩ := child fp tick actual cpu cells
    exact ⟨final,extend_worker run,regs,mem,access⟩

theorem Serial.realize (h : Serial base g msg dst a e s)
    (p : Initial l msg dst base g a)
    (perm : ScopedPermissions sc a.mem) (inc : Includes sc c.sc) : Realized base c env a e s := by
  cases h with
  | early start _ path =>
    have r := (start.linked c).append (place .origin (fun _ => rfl) path)
    exact .native r (r.borrowed_accesses perm)
  | stop start d ok fits hash v path =>
    have first := start.linked c
    have init := Realized.native (env := env) first (first.borrowed_accesses perm)
    have point := hash.realize (env := env) p d ok fits (perm.transport first.keeps_permissions) inc
    have allowed := perm.transport (fun addr => congrFun v.access.perms addr)
    exact (init.append point).append
      (.native (place .origin (fun _ => rfl) path) (path.borrowed_accesses allowed))
  | success start d ok fits hash v branch _ mul _ enc _ release =>
    have first := start.linked c
    have init := Realized.native (env := env) first (first.borrowed_accesses perm)
    have point := hash.realize (env := env) p d ok fits (perm.transport first.keeps_permissions) inc
    have allowed := perm.transport (fun addr => congrFun v.access.perms addr)
    have tail := (((place (base := base) (c := c) .origin (fun _ => rfl) branch).append
      (mul.linked c)).append (enc.linked c)).append (place .origin (fun _ => rfl) release)
    simpa only [List.append_assoc] using
      (init.append point).append (.native tail (tail.borrowed_accesses allowed))

#print axioms place
#print axioms Realized.append
#print axioms Realized.native
#print axioms Native.lift
#print axioms Choice.linked
#print axioms MulHop.linked
#print axioms EncHop.linked
#print axioms extend_worker
#print axioms Through.realize
#print axioms Serial.realize

end Crypto.BlsSign.ARM64.Stages
