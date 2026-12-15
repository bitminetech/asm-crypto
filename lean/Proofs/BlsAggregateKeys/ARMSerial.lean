import Proofs.BlsAggregateKeys.ARMFinish
namespace Crypto.BlsAggregateKeys.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation runDecoded instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.ARM64.Linked (LinkedExecution)
open EthLib.Cryptography.Bls (Fp G1 BLSPubkey)
set_option maxRecDepth 21000
set_option maxHeartbeats 5300000

def instructionBound (s : State) := (list s).length * roundBound + 64

variable {s t : State}

theorem setup_public (a b : State) (pc : a.pc = b.pc) (sp : a.sp = b.sp)
    (l : InitGrants (runDecoded [firstKey] a)) (r : InitGrants (runDecoded [firstKey] b)) :
    decodedEvents setup a = decodedEvents setup b := by
  have x := first_effect a
  have y := first_effect b
  obtain ⟨_,_,_,_,sa,pa,_⟩ := x
  obtain ⟨_,_,_,_,sb,pb,_⟩ := y
  have prefixEq : decodedEvents [firstKey] a = decodedEvents [firstKey] b := by
    simp [firstKey,decodedEvents,instructionObservation,dataAccesses,Arm64.execInstWithSvc,
      Arm64.execAddSubShift,Arm64.evalAddSub,State.advancePC,State.writeReg,State.writeReg64,pc,sp]
  rw [setup_bytes,show firstKey :: initCode = [firstKey] ++ initCode by rfl,decodedEvents_append,
    decodedEvents_append,prefixEq,init_public (pa.trans ((congrArg (· + 4#64) pc).trans pb.symm))
      (sa.trans (sp.trans sb.symm)) l r]

theorem reached (a : Resources s) (b : Resources t) (same : Public s t) :
    ∃ e u v, LinkedExecution (imageAt s.pc) s e u ∧ LinkedExecution (imageAt t.pc) t e v ∧
      e.length ≤ (list s).length * roundBound + 35 ∧ done s (reference (list s)) u ∧
        done t (reference (list t)) v := by
  have count : (list s).length = (header s).count := Header.count_eq _ _
  have eq := same.keys
  cases keys : list s with
  | nil =>
    have nil : (header s).count = 0 := count.symm.trans (by rw [keys];rfl)
    obtain ⟨u,l,r⟩ := a.empty nil
    obtain ⟨v,g,h⟩ := b.empty (same.layout ▸ nil)
    have common : captureEvents t.pc t.sp (listBase t) true ++ emptyTrace (t.pc+328#64) (t.sp-528#64) =
        captureEvents s.pc s.sp (listBase s) true ++ emptyTrace (s.pc+328#64) (s.sp-528#64) := by
      rw [same.pc,same.stack,same.input]
    rw [common] at g
    rw [← eq,keys]
    refine ⟨_,u,v,l,g,?_,r,h⟩
    change 14 ≤ 0 * roundBound + 35
    rw [Nat.zero_mul];decide
  | cons k tail =>
    have nz : (header s).count ≠ 0 := by rw [← count,keys,List.length_cons];omega
    obtain ⟨l,x,g⟩ := a.start nz
    obtain ⟨r,y,h⟩ := b.start (same.layout ▸ nz)
    have pc : (afterCapture s).pc = (afterCapture t).pc := by
      rw [a.capture.1.pc,b.capture.1.pc,same.pc,same.layout]
    have sp : (afterCapture s).sp = (afterCapture t).sp := by
      rw [a.capture.1.stack,b.capture.1.stack,same.stack]
    have common := setup_public _ _ pc sp g h
    have prefixEq : captureEvents s.pc s.sp (listBase s) false =
        captureEvents t.pc t.sp (listBase t) false := by rw [same.pc,same.stack,same.input]
    rw [← prefixEq,← common] at r
    rw [keys] at x
    rw [← eq,keys] at y
    obtain ⟨e,u,v,pa,pb,n,fa,fb⟩ := aggregate same a.toLoopResources b.toLoopResources x y
    rw [← eq,keys]
    refine ⟨_,u,v,l.append pa,r.append pb,?_,fa,fb⟩
    rw [List.length_append]
    have len : (captureEvents s.pc s.sp (listBase s) false ++ decodedEvents setup (afterCapture s)).length = 35 := rfl
    rw [len,Nat.add_comm]
    exact Nat.add_le_add_right n _

theorem paired_serial (a : Resources s) (b : Resources t) (same : Public s t) :
    ∃ u v e, LinkedExecution (imageAt s.pc) s e u ∧ LinkedExecution (imageAt t.pc) t e v ∧
      e.length ≤ instructionBound s ∧ Result s u ∧ Result t v := by
  obtain ⟨e,x,y,l,r,n,fa,fb⟩ := reached a b same
  obtain ⟨u,xa,h⟩ := publish_result a fa
  obtain ⟨v,yb,g⟩ := publish_result b fb
  obtain ⟨sa,ra⟩ := finish a (l.append xa) h
  obtain ⟨sb,rb⟩ := finish b (r.append yb) g
  have out : publishTrace s (reference (list s)) = publishTrace t (reference (list t)) := by
    rw [same.keys]
    cases reference (list t) <;> simp only [publishTrace,same.pc,same.stack,same.output]
  have ret : exitTrace s = exitTrace t := by
    unfold exitTrace;rw [same.pc,same.stack,same.link]
  rw [← out,← ret] at sb
  refine ⟨_,_,_,sa,sb,?_,ra,rb⟩
  have copy : (publishTrace s (reference (list s))).length ≤ 21 := by
    cases reference (list s)
    · exact Nat.zero_le _
    · exact Nat.le_refl _
  have last : (exitTrace s).length = 8 := rfl
  rw [List.length_append,List.length_append,last,instructionBound]
  omega

#print axioms paired_serial
end Crypto.BlsAggregateKeys.ARM64
