import Proofs.BlsMillerAdd.ARMStagePath

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1400000
namespace Crypto.BlsMillerAdd.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.BlsMiller (Layout)
open Crypto.BlsMiller.ARM64 (Path Trace Context replay_main sumAnchor)
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (call_state addImm fragment_replay checkStraightLine_permitted)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_length)
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame call_observation_public)
open Crypto.BlsG2Double.ARM64 (observed)

private theorem fetched_call {base : Word} {s : Arm64.State} {site : Nat} {d : Word}
    (pc : s.pc = base + BitVec.ofNat 64 site) (fits : site < 2 ^ 64) (live : s.status = .Running)
    (loaded : (program base).CodeLoaded s.mem)
    (decode : Crypto.Poly1305.ARM64.decodeAt program site = some (.bl d)) :
    Path true base s [instructionObservation (.bl d) s] (execute (.bl d) s) := by
  have declared : (program base).fetch s.pc = some (.bl d) := by
    have atSite : (s.pc - base).toNat = site := by rw [pc, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
    change (((program base).readWordOff (s.pc - base).toNat).bind Arm64.decode) = _
    rw [atSite]
    exact decode
  have after : (execute (.bl d) s).status = .Running := by
    rw [Crypto.Poly1305.ARM64.call_state]
    exact live
  exact Crypto.ARM64.Linked.LinkedExecution.step (imageAt := Crypto.BlsMiller.ARM64.program true base) (routine := Crypto.BlsMiller.ARM64.Image.main) (.call _) live declared (loaded_fetch_of_fetch loaded declared) (.nil _ after)

def jumpEvents (s : State) :=
  decodedEvents sumArgs s ++ [instructionObservation sumCall (runDecoded sumArgs s)]

variable {base : Word} {s t entry : State}

theorem jump_state (s : State) :
    let t := runDecoded sumArgs s
    t.status = s.status ∧ t.sp = s.sp ∧ t.pc = s.pc + 12#64 ∧ (sumEntry s).sp = s.sp := by
  unfold sumEntry sumCall
  rw [call_state]
  exact ⟨rfl,rfl,by change s.pc+4#64+4#64+4#64 = _; simp [BitVec.add_assoc],rfl⟩

theorem jump_path (pc : s.pc = base + 360#64) (live : s.status = .Running)
    (loaded : (program base).CodeLoaded s.mem) : Path true base s (jumpEvents s) (sumEntry s) := by
  have check := exact_fragments.2.2.2.2.2.1
  obtain ⟨_,r⟩ := fragment_replay (bytes := Image.arm64Instructions) (base := base) (s := s)
    check pc loaded ((jump_state s).1.trans live)
  have path := replay_main (k := true) (base := base) r (checkStraightLine_permitted check)
  rw [observed r] at path
  have here : (runDecoded sumArgs s).pc = base + BitVec.ofNat 64 372 := by
    rw [(jump_state s).2.2.1,pc,BitVec.add_assoc]
    rfl
  exact path.append (fetched_call here (by decide) ((jump_state s).1.trans live) (path.keeps_code loaded)
    (d := BitVec.ofInt 64 (Image.arm64G2AddDelta - 372)) exact_fragments.2.2.2.2.2.2.1)

theorem jump_frame (s : State) : RegisterFrame platform s (sumEntry s) := by
  apply (decoded_register_frame platform sumArgs s (by decide +kernel)).trans
  unfold sumEntry sumCall
  rw [call_state]
  refine ⟨?_,rfl,rfl,rfl⟩
  intro reg known
  have eq : reg.toNat = 18 := beq_iff_eq.mp known
  have notLink : reg ≠ 30#5 := by intro h; rw [h] at eq; simp at eq
  simp (config := {decide := true}) [State.writeReg64,State.readReg64,Arm64.RegFile.read,Arm64.RegFile.write,
    State.setPC,notLink]

theorem jump_public (pc : s.pc = t.pc) (sp : s.sp = t.sp) : jumpEvents s = jumpEvents t := by
  have here := (jump_state s).2.2.1.trans ((congrArg (· + 12#64) pc).trans (jump_state t).2.2.1.symm)
  have stack := (jump_state s).2.1.trans (sp.trans (jump_state t).2.1.symm)
  unfold jumpEvents sumCall
  rw [call_observation_public _ here stack]
  simp (config := {decide := true}) [sumArgs,decodedEvents,instructionObservation,dataAccesses,addImm,
    Arm64.execInstWithSvc,Arm64.execAddSubImm,Arm64.evalAddSub,State.readReg,State.writeReg,
    State.writeReg64,State.advancePC,pc,sp]

structure SumSite (base : Word) (l : Layout) (own : Nat) (child : State) : Prop where
  ctx : Context true base l own child
  pc : child.pc = sumAnchor base
  link : child.readReg64 .lr = base + 376#64
  live : child.status = .Running
  stack : BlsG2Add.ARM64.stackRegion child = l.spill
  sp : child.sp = l.work
  first : (BlsG2Add.ARM64.layout child).first = l.work + 288#64
  second : (BlsG2Add.ARM64.layout child).second = l.work
  dst : (BlsG2Add.ARM64.layout child).destination = l.t

def setupEvents (s : State) := stageEvents s ++ jumpEvents (stagedState s)
def setupCount := stageCount + (sumArgs.length + 1)

theorem setup_length (s : State) : (setupEvents s).length = setupCount := by
  rw [setupEvents,List.length_append,stage_length,jumpEvents,List.length_append,decodedEvents_length,
    List.length_singleton,setupCount]

theorem stage_site (a : Ready base (locations entry) 768 s 252) :
    let u := sumEntry (stagedState s)
    Path true base s (setupEvents s) u ∧ RegisterFrame platform s u ∧
      SumSite base (locations entry) 768 u ∧ Staged (locations entry) s.mem u.mem ∧
      (∀ p, ¬((locations entry).bank .work).Contains p → u.mem.cells p = s.mem.cells p) := by
  have v := a.ctx.bounds.space.valid
  have r := a.moves.rights
  obtain ⟨_,p,next,live⟩ := stage_result v rfl a.pointers a.pc r
  obtain ⟨staged,pc,link,status,frame⟩ := sum_prepared v a.pointers a.pc r
  obtain ⟨_,_,first,second,dst,_,_,stack⟩ := sum_entry base _ entry p next
  obtain ⟨path,f⟩ := stage_path a
  have run := path.append (jump_path next (live.trans a.live) (path.keeps_code (a.ctx.code .main)))
  have child := a.ctx.advance run (fun q h => frame q fun hit =>
    h (a.ctx.bounds.space.owned_bank (b := .work) (by decide) q hit))
  exact ⟨run,f.trans (jump_frame _),⟨child,pc,link,status.trans a.live,stack,
    (jump_state _).2.2.2.trans p.sp,first,second,dst⟩,staged,frame⟩

theorem setup_public {l : Layout} {own : Nat} (a : Ready base l own s 252) (b : Ready base l own t 252) :
    setupEvents s = setupEvents t := by
  obtain ⟨_,x,p,_⟩ := stage_result a.ctx.bounds.space.valid a.ctx.bounds.kind a.pointers a.pc a.moves.rights
  obtain ⟨_,y,q,_⟩ := stage_result b.ctx.bounds.space.valid b.ctx.bounds.kind b.pointers b.pc b.moves.rights
  exact congrArg₂ List.append (stage_public a b) (jump_public (p.trans q.symm) (x.sp.trans y.sp.symm))

#print axioms jump_state
#print axioms jump_path
#print axioms jump_frame
#print axioms jump_public
#print axioms setup_length
#print axioms stage_site
#print axioms setup_public

end Crypto.BlsMillerAdd.ARM64
