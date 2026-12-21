import Proofs.KzgRecoverCellsAndKzgProofs.ARMPointLoop

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.PointLoop
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Blocks (Context Installed Path)
open Transform (Log)
open EthLib.Cryptography.Kzg (CosetEvals)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.BlsMillerLoop (Stack Unchanged)
open EthLib.Cryptography.Bls (Fr)
open Arena (area Impact)
open Short (Domain Holds polynomial digit value)
open Pipeline (absent)

variable {l : Layout} {v : Input} {c : Context} {s t u r w z : State} {xs log tr : Log}
  {ys : List CosetEvals} {i j : Nat} {x : Fr} {p : Pointwise.Stage}

open Pointwise (Stage Buffers)
open Products (index)
open Duplicate (Core)
open FactorCall (Keep)
open Short (temp)


structure Begin (p : Stage) (c : Context) (l : Layout) (v : Input) (u : State)
    (ys : List CosetEvals) (s : State) : Prop extends Core l v u ys s where
  pc : s.pc = c.base + BitVec.ofNat 64 (offset p .init)
  buffers : Buffers l v ys.toArray p 0 s.mem
  values : s.readReg64 .x28 = (area l v .values).base
  src : p = .times → s.readReg64 .x27 = (area l v .coefficients).base
  ext : p = .quotient → s.readReg64 .x26 = (area l v .extended).base

theorem beginTimes (h : Spectral.Evaluated c l v u ys s) :
    Begin .times c l v u ys s := by
  refine ⟨h.toCore,h.pc,?_,h.dest,fun _ => h.source,by intro e;cases e⟩
  refine ⟨?_,h.eval,fun _ => h.both.coeff⟩
  rw [Pointwise.first]
  exact h.both.extended

theorem Begin.init (h : Begin p c l v u ys s) :
    Head p c l v u ys 0 (move p .init s) := by
  have eq : let t := move p .init s
      Factors.main t = Factors.main s ∧ t.mem = s.mem ∧ t.status = s.status ∧
      index t = 0 ∧ t.pc = s.pc + 8#64 ∧ Ptr p l v t := by
    have work := h.work
    have vals := h.values
    cases p
    · have src := h.src rfl
      simp (config := {decide := true}) [move,code,runDecoded,execInstWithSvc,execAddSubImm,evalAddSub,
        addWithCarry64_add,execMoveWide,State.readReg,State.writeReg,State.writeReg64,State.advancePC,RegFile.write,
        Factors.main,bank,index,State.readReg64,RegFile.read,BitVec.add_assoc]
      exact ⟨by rw [Arena.base,← work];rfl,src,vals⟩
    · have ext := h.ext rfl
      simp (config := {decide := true}) [move,code,runDecoded,execInstWithSvc,execAddSubImm,evalAddSub,
        addWithCarry64_add,execMoveWide,State.readReg,State.writeReg,State.writeReg64,State.advancePC,RegFile.write,
        Factors.main,bank,index,State.readReg64,RegFile.read,BitVec.add_assoc]
      exact ⟨ext,by rw [Arena.base,← work];rfl,vals⟩
  obtain ⟨regs,m,live,i,pc,ptr⟩ := eq
  refine ⟨⟨unchanged h.toCore m regs (live.trans h.live),ptr,i,?_⟩,?_⟩
  · rw [m];exact h.buffers
  · rw [pc,h.pc,BitVec.add_assoc]
    cases p <;> rfl

theorem Begin.trace (h : Begin p c l v u ys s) (g : Begin p c l v w ys t)
    (top : (stack u).body = (stack w).body) :
    events p .init s = events p .init t := by
  have pc := h.pc.trans g.pc.symm
  have sp := h.sp.trans (top.trans g.sp.symm)
  cases p <;> simp (config := {decide := true}) [events,code,pc,sp,decodedEvents,instructionObservation,
    dataAccesses,execInstWithSvc,execAddSubImm,evalAddSub,State.readReg,State.writeReg64,
    State.writeReg,State.advancePC,RegFile.write]

#print axioms beginTimes
#print axioms Begin.init
#print axioms Begin.trace
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.PointLoop
