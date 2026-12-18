import Proofs.BlsMillerAdd.ARMCyclePath
import Proofs.BlsMillerAdd.ARMStage

set_option autoImplicit false
set_option maxRecDepth 21000
set_option maxHeartbeats 1600000
namespace Crypto.BlsMillerAdd.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses)
open Crypto.BlsMiller (Layout)
open Crypto.BlsMiller.ARM64 (Path Trace replay_main)
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (addImm fragment_replay checkStraightLine checkStraightLine_permitted)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_length)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.BlsG2Double.ARM64 (observed)
open Crypto.BlsG2Add.ARM64 (CopyReady)
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame)

variable {s t : State} {l : Layout} {base src dst : Word} {n : Nat}

theorem Started.loop (h : Started l s t src dst n) (pos : 0 < n) (short : n ≤ 18)
    (r : CopyReady s src dst n) : Loop t n := by
  refine ⟨?_,pos,short,h.count⟩
  rw [h.source,h.target]
  exact ⟨r.sourceValid,r.outputValid,r.separated,
    fun i => by rw [h.memory]; exact r.reads i,fun i => by rw [h.memory]; exact r.writes i⟩

theorem Started.paired {u v : State} (a : Started l s t src dst n) (b : Started l u v src dst n)
    (la : Loop t n) (lb : Loop v n) (pc : s.pc = u.pc) :
    loopEvents t n = loopEvents v n :=
  la.public lb (by rw [a.pc,b.pc,pc]) (a.pointers.sp.trans b.pointers.sp.symm)
    (a.source.trans b.source.symm) (a.target.trans b.target.symm) (Nat.le_refl _)

def qEvents (s : State) := decodedEvents copyQ s ++ loopEvents (runDecoded copyQ s) 12

theorem q_length (s : State) : (qEvents s).length = copyQ.length + 12 * copyCycle.length := by
  rw [qEvents,List.length_append,decodedEvents_length,loop_length]

theorem q_path (p : Pointers l s) (pc : s.pc = base + 252#64)
    (live : s.status = .Running) (loaded : (program base).CodeLoaded s.mem)
    (loop : Loop (runDecoded copyQ s) 12) :
    Path true base s (qEvents s) (afterQ s) ∧ RegisterFrame platform s (afterQ s) := by
  have a := q_setup p
  obtain ⟨_,r⟩ := fragment_replay (bytes := Image.arm64Instructions) (base := base) (s := s)
    exact_fragments.1 pc loaded (a.live.trans live)
  have path := replay_main (k := true) (base := base) r (checkStraightLine_permitted exact_fragments.1)
  rw [observed r] at path
  have cursor : (runDecoded copyQ s).pc = base + BitVec.ofNat 64 264 := by
    rw [a.pc,pc,BitVec.add_assoc]
    rfl
  obtain ⟨last,frame⟩ := loop.path exact_fragments.2.1 cursor (path.keeps_code loaded)
    (a.live.trans live) (Nat.le_refl _)
  exact ⟨path.append last,(decoded_register_frame platform copyQ s (by decide +kernel)).trans frame⟩

theorem q_public (x : Pointers l s) (y : Pointers l t) (pc : s.pc = t.pc)
    (a : Loop (runDecoded copyQ s) 12) (b : Loop (runDecoded copyQ t) 12) :
    qEvents s = qEvents t := by
  apply congrArg₂ List.append _ ((q_setup x).paired (q_setup y) a b pc)
  simp (config := {decide := true}) [copyQ,decodedEvents,instructionObservation,dataAccesses,move,
    Arm64.execInstWithSvc,Arm64.execLogicalShift,Arm64.evalLogical,
    Arm64.execMoveWide,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.advancePC,pc,x.sp,y.sp]

def tEvents (s : State) := decodedEvents copyT s ++ loopEvents (runDecoded copyT s) 18

theorem t_length (s : State) : (tEvents s).length = copyT.length + 18 * copyCycle.length := by
  rw [tEvents,List.length_append,decodedEvents_length,loop_length]

theorem t_path (p : Pointers l s) (pc : s.pc = base + 332#64)
    (live : s.status = .Running) (loaded : (program base).CodeLoaded s.mem)
    (loop : Loop (runDecoded copyT s) 18) :
    Path true base s (tEvents s) (afterT s) ∧ RegisterFrame platform s (afterT s) := by
  have a := t_setup p
  obtain ⟨_,r⟩ := fragment_replay (bytes := Image.arm64Instructions) (base := base) (s := s)
    exact_fragments.2.2.2.1 pc loaded (a.live.trans live)
  have path := replay_main (k := true) (base := base) r (checkStraightLine_permitted exact_fragments.2.2.2.1)
  rw [observed r] at path
  have cursor : (runDecoded copyT s).pc = base + BitVec.ofNat 64 344 := by
    rw [a.pc,pc,BitVec.add_assoc]
    rfl
  obtain ⟨last,frame⟩ := loop.path exact_fragments.2.2.2.2.1 cursor (path.keeps_code loaded)
    (a.live.trans live) (Nat.le_refl _)
  exact ⟨path.append last,(decoded_register_frame platform copyT s (by decide +kernel)).trans frame⟩

theorem t_public (x : Pointers l s) (y : Pointers l t) (pc : s.pc = t.pc)
    (a : Loop (runDecoded copyT s) 18) (b : Loop (runDecoded copyT t) 18) :
    tEvents s = tEvents t := by
  apply congrArg₂ List.append _ ((t_setup x).paired (t_setup y) a b pc)
  simp (config := {decide := true}) [copyT,decodedEvents,instructionObservation,dataAccesses,move,addImm,
    Arm64.execInstWithSvc,Arm64.execLogicalShift,Arm64.evalLogical,Arm64.execAddSubImm,
    Arm64.evalAddSub,Arm64.execMoveWide,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.advancePC,pc,x.sp,y.sp]

#print axioms Started.loop
#print axioms Started.paired
#print axioms q_length
#print axioms q_path
#print axioms q_public
#print axioms t_length
#print axioms t_path
#print axioms t_public

end Crypto.BlsMillerAdd.ARM64
