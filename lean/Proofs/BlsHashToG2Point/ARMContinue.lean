import Proofs.BlsHashToG2Point.ARMBranchReplay
import Proofs.BlsHashToG2Point.ARMPositions

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.ARM64.Stages

open Crypto.Baseline
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

structure ReadyToBranch (base : BitVec 64) (s : Arm64.State) : Prop where
  loaded : (imageAt base .wrapper).CodeLoaded s.mem
  live : s.status = .Running

structure Continued (base : BitVec 64) (pos : Nat)
    (s : Arm64.State) (events : List InstructionObservation) (t : Arm64.State) : Prop where
  replay : LinkedExecution (imageAt base) s events t
  pc : t.pc = base + BitVec.ofNat 64 pos
  memory : t.mem = s.mem
  status : t.readReg64 .x0 = s.readReg64 .x0
  pcOnly : t = s.setPC t.pc

variable {base : BitVec 64} {s t : Arm64.State}

theorem continue_test (second ok : Bool)
    (a : ReadyToBranch base s) (b : ReadyToBranch base t)
    (ps : s.pc = base + BitVec.ofNat 64 (statusOffset second))
    (pt : t.pc = base + BitVec.ofNat 64 (statusOffset second))
    (hs : s.readReg64 .x0 = if ok then 0#64 else 10#64)
    (ht : t.readReg64 .x0 = if ok then 0#64 else 10#64) (stack : s.sp = t.sp) :
    ∃ u v e, List.length e ≤ 2 ∧ Continued base (nextOffset second ok) s e u ∧
      Continued base (nextOffset second ok) t e v := by

  have left := status_replay second ok s ps hs a.loaded a.live
  have right := status_replay second ok t pt ht b.loaded b.live
  rw [← stack] at right
  exact ⟨_,_,_,by exact Nat.le_succ _,⟨left,rfl,rfl,rfl,rfl⟩,⟨right,rfl,rfl,rfl,rfl⟩⟩

theorem continue_pair {l : Layout} {i : Phase} (live : 0 < i.remaining)
    (a : ReadyToBranch base s) (b : ReadyToBranch base t)
    (ps : s.pc = base + BitVec.ofNat 64 ((site i live).offset + 4))
    (pt : t.pc = base + BitVec.ofNat 64 ((site i live).offset + 4))
    (hs : i.Branch l (s.readReg64 .x0)) (ht : i.Branch l (t.readReg64 .x0)) (stack : s.sp = t.sp) :
    ∃ u v e, List.length e ≤ 2 ∧ Continued base (position (i.advance l)) s e u ∧
      Continued base (position (i.advance l)) t e v := by
  by_cases h0 : i = .swu0
  · subst i
    have pos : position (Phase.advance l .swu0) = nextOffset false (l.accepts 0) := by
      change position (if l.accepts 0 then .swu1 else .failure) = _
      cases l.accepts 0 <;> rfl
    rw [pos]
    exact continue_test false (l.accepts 0) a b ps pt hs ht stack
  by_cases h1 : i = .swu1
  · subst i
    have pos : position (Phase.advance l .swu1) = nextOffset true (l.accepts 1) := by
      change position (if l.accepts 1 then .iso0 else .failure) = _
      cases l.accepts 1 <;> rfl
    rw [pos]
    exact continue_test true (l.accepts 1) a b ps pt hs ht stack
  rw [ordinary_link (l := l) live h0 h1] at ps pt
  exact ⟨s,t,[],Nat.zero_le _,⟨.nil _ a.live,ps,rfl,rfl,rfl⟩,
    ⟨.nil _ b.live,pt,rfl,rfl,rfl⟩⟩

#print axioms continue_test
#print axioms continue_pair

end Crypto.BlsHashToG2Point.ARM64.Stages
