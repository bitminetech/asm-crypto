import Proofs.BlsMiller.ARMChild
import Proofs.BlsMillerAdd.ARMBounds

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2950000
namespace Crypto.BlsMillerAdd.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine fragment_replay checkStraightLine_permitted
  decodeAt call_state)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.BlsMiller (Layout Stage)
open Crypto.BlsMiller.ARM64 (Path Trace Context replay_main)
open Crypto.BlsFp6Mul.ARM64 (keepPlatform)
open Crypto.AES128CTR.ARM64 (RegisterFrame preservesRegisters decoded_register_frame
  PublicRegisters replay_public checkPublicFragment call_observation_public needsFlags)
open Arm64 (State)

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

private theorem checks (stage : Stage) :
    (arguments stage).all (preservesRegisters keepPlatform) = true ∧
    checkPublicFragment [19,20,21,22,23] (arguments stage) = true ∧
    needsFlags (arguments stage) = false := by
  rcases stage with ⟨op,left,right,dest⟩
  cases op <;> simp only [arguments,address,List.cons_append,List.nil_append]
  all_goals
    cases left.bank <;> cases right.bank <;> cases dest.bank <;> exact ⟨rfl,rfl,rfl⟩

variable {base : Word} {s t : State} {l : Layout} {own off site : Nat} {stage : Stage}

theorem prefix_frame (stage : Stage) (site : Nat) (s : State) :
    RegisterFrame keepPlatform s (entered stage site s) := by
  have prep : RegisterFrame keepPlatform s (prepared stage s) :=
    decoded_register_frame keepPlatform (arguments stage) s (checks stage).1
  apply prep.trans
  unfold entered call
  rw [call_state]
  refine ⟨?_,rfl,rfl,rfl⟩
  intro reg known
  have kept : 18 ≤ reg.toNat ∧ reg.toNat ≤ 29 := of_decide_eq_true known
  have notLink : reg ≠ 30#5 := by intro h; rw [h] at kept; simp at kept
  simp (config := {decide := true}) [State.writeReg64, State.readReg64,
    Arm64.RegFile.read, Arm64.RegFile.write, State.setPC, notLink]

structure Ready (base : Word) (l : Layout) (own : Nat) (s : State) (off : Nat) : Prop where
  ctx : Context true base l own s
  pointers : Pointers l s
  pc : s.pc = base + BitVec.ofNat 64 off
  live : s.status = .Running

structure Prelude (base : Word) (stage : Stage) (site : Nat) (s : State) (es : Trace) : Prop where
  path : Path true base s es (entered stage site s)
  record : ∃ head, Replay (program base) s (arguments stage) head (prepared stage s) ∧
    es = head ++ [instructionObservation (call stage site) (prepared stage s)]

theorem prefix_run (a : Ready base l own s off) (grant : schedule.grant off stage site = true)
    (addr : (prepared stage s).pc = base + BitVec.ofNat 64 site) :
    ∃ es, Prelude base stage site s es ∧ (base + BitVec.ofNat 64 (site + 4)).toNat % 4 = 0 := by
  simp only [schedule,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at grant
  have arg := argument_effect stage s a.pointers
  have loaded : (program base).CodeLoaded s.mem := a.ctx.code .main
  obtain ⟨es,run⟩ := fragment_replay (bytes := Image.arm64Instructions) grant.1.2 a.pc loaded
    (arg.live.trans a.live)
  have first := replay_main (k := true) (base := base) run (checkStraightLine_permitted grant.1.2)
  have branch := fetched_call addr grant.1.1.2 (arg.live.trans a.live)
    (first.keeps_code loaded) (d := BitVec.ofInt 64 (delta stage.op - site)) grant.2
  refine ⟨_,⟨first.append branch,es,run,rfl⟩,?_⟩
  have align := a.ctx.bounds.alignedBase
  have next : site % 4 = 0 := grant.1.1.1.2
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2^64),
    Nat.add_mod,Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2^64)]
  omega

theorem Prelude.public {es fs : Trace} (a : Ready base l own s off) (b : Ready base l own t off)
    (p : Prelude base stage site s es) (q : Prelude base stage site t fs) : es = fs := by
  obtain ⟨_,x,rfl⟩ := p.record
  obtain ⟨_,y,rfl⟩ := q.record
  have pc := a.pc.trans b.pc.symm
  have same : PublicRegisters [19,20,21,22,23] s t := by
    refine ⟨pc,a.pointers.sp.trans b.pointers.sp.symm,?_⟩
    intro r hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl | rfl | rfl | rfl | rfl
    exacts [a.pointers.line.trans b.pointers.line.symm,a.pointers.point.trans b.pointers.point.symm,a.pointers.affine.trans b.pointers.affine.symm,a.pointers.scalar.trans b.pointers.scalar.symm,a.pointers.work.trans b.pointers.work.symm]
  have head := (replay_public x y same (fun h => by rw [(checks stage).2.2] at h; cases h)
    (checks stage).2.1).1
  have left := argument_effect stage s a.pointers
  have right := argument_effect stage t b.pointers
  have here : (prepared stage s).pc = (prepared stage t).pc := by rw [left.pc,right.pc,pc]
  have sp := left.pointers.sp.trans right.pointers.sp.symm
  rw [head,show instructionObservation (call stage site) (prepared stage s) =
    instructionObservation (call stage site) (prepared stage t) from
      call_observation_public _ here sp]

theorem Prelude.length {es : Trace} (p : Prelude base stage site s es) :
    es.length = (arguments stage).length + 1 := by
  obtain ⟨_,x,rfl⟩ := p.record
  rw [List.length_append,x.event_count,List.length_singleton]

#print axioms prefix_frame
#print axioms prefix_run
#print axioms Prelude.public
#print axioms Prelude.length

end Crypto.BlsMillerAdd.ARM64
