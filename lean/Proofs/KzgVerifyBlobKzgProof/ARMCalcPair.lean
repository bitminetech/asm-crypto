import Proofs.KzgVerifyBlobKzgProof.ARMCalcLaunch

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.Kzg.VerifyBlobKzgProof.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {v : Input} {l : Layout} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.KzgVerifyBlobKzgProof.Image

variable {b : State}

open Crypto.BlsHashToG2Point.ARM64 (returned)
variable {fast : Bool}


open Wrapper.Follow
variable {c : Calculation}
theorem AtCalc.paired (p : Entry l v base a) (q : Entry l v base b)
    (h : AtCalc l v base fast a s c) (g : AtCalc l v base fast b t c) (same : Same a b) :
    ∃ e, List.length e = 1 ∧
      LinkedExecution (imageAt base) s e (entered c base s) ∧
      LinkedExecution (imageAt base) t e (entered c base t) := by

  have left := Wrapper.Follow.call_replay c s h.pc (p.image _ h.step.trail.toEffect) h.regs.live
  have right := Wrapper.Follow.call_replay c t g.pc (q.image _ g.step.trail.toEffect) g.regs.live
  have eq : s.sp = t.sp := by rw [h.regs.sp,g.regs.sp];simp only [stack,Stack.body,same.sp]
  rw [eq] at left
  exact ⟨_,rfl,left,right⟩


structure CalcGrants (l : Layout) (v : Input) (base : Address) (a : State) : Prop where
  rights : Rights l v base a
  write : a.mem.canWrite l.temp.base 8 = true
  pool : ∀ s : State, Effect l v (stack a) (memory a) (memory s) →
    s.mem.canRead (base + BitVec.ofInt 64 arm64CapacityDelta) 8 = true ∧
    s.mem.read64 (base + BitVec.ofInt 64 arm64CapacityDelta) = 131240#64

inductive CalcPath (base : Address) (c : Calculation) :
    State → List InstructionObservation → State → Prop where
  | run {s u z t : State} {e r f}
      (prefixRun : LinkedExecution (imageAt base) s e u)
      (sizeRun : CapacityStep base c u r z)
      (suffixRun : LinkedExecution (imageAt base) z f t) :
      CalcPath base c s (e ++ r :: f) t

def calcLog (c : Calculation) (s : State) (dst : Address) : List InstructionObservation :=
  prefixLog s ++ [capacityEvent c (s.pc+20#64) s.sp,
    ⟨s.pc+24#64,s.pc+28#64,s.sp,s.sp,[⟨true,dst,8⟩]⟩]


theorem Calculate.args (p : CalcGrants l v base a) (h : Calculate l v base fast a s c) :
    CalcPath base c s (calcLog c s l.temp.base) (arranged c s) := by
  let u := prefixed c s
  let z := Wrapper.Follow.sized c u
  have pc : u.pc = base + BitVec.ofNat 64 (argPC c + 20) := by
    have eq : u.pc = s.pc + 20#64 := by cases c <;> rfl
    rw [eq,h.pc,BitVec.add_assoc]
    cases c <;> rfl
  have read : Literal c u := by
    cases c with
    | evaluate => trivial
    | challenge =>
      change u.mem.canRead (u.pc + 18712#64) 8 = true ∧ u.mem.read64 (u.pc + 18712#64) = 131240#64
      rw [pc,BitVec.add_assoc]
      exact p.pool s h.step.trail.toEffect
  have loaded := p.rights.entry.image s h.step.trail.toEffect
  have start := prefix_linked c s h.pc h.regs.live loaded
  have live : u.status = .Running := by cases c <;> exact h.regs.live
  have mem : u.mem = s.mem := by cases c <;> rfl
  have mid := capacity_step c u pc (by rw [mem];exact loaded) live read
  have site : z.pc = base + BitVec.ofNat 64 (argPC c + 24) := by
    change u.pc + 4#64 = _
    rw [pc,BitVec.add_assoc]
    cases c <;> rfl
  have dst : z.readReg64 .x2 = l.temp.base := by
    have eq : z.readReg64 .x2 = s.readReg64 .x25 + 138240#64 := by
      cases c <;> simp (config := {decide := true}) [z,u,Wrapper.Follow.sized,prefixed,
        Arm64.State.setPC,Arm64.State.readReg64,Arm64.State.writeReg64,Arm64.RegFile.write,Arm64.RegFile.read]
    exact eq.trans h.temp
  have grant : z.mem.canWrite (z.readReg64 .x2) 8 = true := by
    rw [dst]
    change u.mem.canWrite _ _ = _
    rw [mem]
    have perm : s.mem.perm = a.mem.perm := h.step.trail.access.perms
    simpa only [Arm64.Memory.canWrite,Arm64.Memory.allPerm,perm] using p.write
  have finish := store_linked c z site live (by change (imageAt base .wrapper).CodeLoaded u.mem;rw [mem];exact loaded) grant
  have log : calcLog c s l.temp.base = prefixLog s ++ capacityEvent c u.pc u.sp :: storeLog z := by
    have pc' : u.pc = s.pc + 20#64 := by cases c <;> rfl
    have sp' : u.sp = s.sp := by cases c <;> rfl
    have zp : z.pc = u.pc + 4#64 := rfl
    have zs : z.sp = u.sp := rfl
    rw [calcLog,storeLog,dst,zp,zs,pc',sp']
    simp only [BitVec.add_assoc]
    rfl
  rw [log]
  exact .run start mid finish

#print axioms AtCalc.paired
#print axioms Calculate.args

end Crypto.Kzg.VerifyBlobKzgProof.ARM64.Stages
