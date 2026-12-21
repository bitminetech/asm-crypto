import Proofs.KzgVerifyCellKzgProofBatch.ARMRowReport

set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 4000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Rows

open Blocks (Context Installed Path)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

inductive Counter where
  | restart (proof : Bool)
  | increment (r : Rows)

namespace Counter

def loop : Counter → Rows
  | .restart proof => if proof then .proofs else .cells
  | .increment r => r

def start : Counter → Nat
  | .restart proof => Edge.offset (.beginLoop proof)
  | .increment r => (site r).increment

def ops : Counter → List Instr
  | .restart _ => reset
  | .increment r => back r

def value (k : Counter) (s : State) : BitVec 64 :=
  match k with
  | .restart _ => 0
  | .increment _ => s.readReg64 .x27 + 1

def out (k : Counter) (s : State) := runDecoded k.ops s

structure At (c : Context) (k : Counter) (s : State) : Prop where
  pc : s.pc = c.base + BitVec.ofNat 64 k.start
  image : Installed c s
  live : s.status = .Running

variable {c : Context} {s t : State} {k : Counter}

theorem At.effect (h : At c k s) :
    let u := k.out s
    u.pc = c.base + BitVec.ofNat 64 (site k.loop).start ∧
    Arrays.Keep s u ∧ u.mem = s.mem ∧ u.readReg64 .x27 = k.value s := by
  cases k with
  | restart proof =>
    cases proof <;> simp (config := {decide := true}) [out,ops,reset,runDecoded,execInstWithSvc,
      execMoveWide,State.writeReg,State.writeReg64,State.readReg64,State.advancePC,RegFile.read,
      RegFile.write,h.pc,Arrays.Keep,value,loop,start,Edge.offset,site,BitVec.add_assoc]
  | increment r =>
    simp only [out,ops,advance,loop,value,h.pc,start,(site r).back]
    simp (config := {decide := true}) [Arrays.Keep,State.setPC,State.writeReg64,State.readReg64,RegFile.write,RegFile.read]

theorem At.path (h : At c k s) :
    Path c s (decodedEvents k.ops s) (k.out s) := by
  have live : (k.out s).status = .Running := h.effect.2.1.2.2.2.2.2.2.2.2.2.trans h.live
  cases k with
  | restart p => exact Edge.replay (.beginLoop p) _ h.pc h.image live
  | increment r => exact replay r .back _ h.pc h.image live

theorem At.paired (h : At c k s) (g : At c k t) (sp : s.sp = t.sp) :
    ∃ log, Path c s log (k.out s) ∧ Path c t log (k.out t) ∧ log.length = k.ops.length := by
  have pc := h.pc.trans g.pc.symm
  have eq : decodedEvents k.ops s = decodedEvents k.ops t := by
    cases k with
    | restart _ =>
      simp (config := {decide := true}) [ops,reset,decodedEvents,instructionObservation,
        dataAccesses,execInstWithSvc,execMoveWide,State.advancePC,State.writeReg,State.writeReg64,pc,sp]
    | increment r =>
      rw [ops,(events r s).2,(events r t).2,advance,advance]
      simp only [State.setPC,pc,sp]
  refine ⟨_,h.path,eq.symm ▸ g.path,?_⟩
  cases k <;> rfl

#print axioms At.effect
#print axioms At.paired
end Counter
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Rows
