import Proofs.BlsHashToG2Point.RISCVBranchReplay
import Proofs.BlsHashToG2Point.RISCVPositions

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.RISCV64.Stages

open Crypto.Baseline
open Crypto.RISCV64 (CPU Access)
open Crypto.Poly1305.RISCV64 (CodeGrants)

structure ReadyToBranch (base : BitVec 64) (s : CPU) : Prop where
  loaded : CodeLoadedAt base s
  code : CodeGrants riscvInstructions base s

structure Continued (base : BitVec 64) (pos : Nat)
    (s : CPU) (events : List (List Access)) (t : CPU) : Prop where
  replay : Replay base s events t
  pc : t.pc = base + BitVec.ofNat 64 pos
  memory : t.mem = s.mem
  status : t.reg 10#5 = s.reg 10#5
  registers : ∀ r, t.reg r = s.reg r

variable {base : BitVec 64} {s t : CPU}

theorem continue_test (second ok : Bool)
    (a : ReadyToBranch base s) (b : ReadyToBranch base t)
    (ps : s.pc = base + BitVec.ofNat 64 (statusOffset second))
    (pt : t.pc = base + BitVec.ofNat 64 (statusOffset second))
    (hs : s.reg 10#5 = if ok then 0#64 else 10#64)
    (ht : t.reg 10#5 = if ok then 0#64 else 10#64) :
    ∃ u v e, List.length e ≤ 2 ∧ Continued base (destination second ok) s e u ∧
      Continued base (destination second ok) t e v := by

  have left := status_replay second s ps a.loaded a.code
  have right := status_replay second t pt b.loaded b.code
  have p := route_status second s
  have q := route_status second t
  exact ⟨_,_,_,Nat.le_succ _,⟨left,branch_position p ps hs,p.memory,p.regs _,p.regs⟩,
    ⟨right,branch_position q pt ht,q.memory,q.regs _,q.regs⟩⟩

theorem continue_pair {l : Layout} {i : Phase} (live : 0 < i.remaining)
    (a : ReadyToBranch base s) (b : ReadyToBranch base t)
    (ps : s.pc = base + BitVec.ofNat 64 ((site i live).offset + 4))
    (pt : t.pc = base + BitVec.ofNat 64 ((site i live).offset + 4))
    (hs : i.Branch l (s.reg 10#5)) (ht : i.Branch l (t.reg 10#5)) :
    ∃ u v e, List.length e ≤ 2 ∧ Continued base (position (i.advance l)) s e u ∧
      Continued base (position (i.advance l)) t e v := by
  by_cases h0 : i = .swu0
  · subst i
    have pos : position (Phase.advance l .swu0) = destination false (l.accepts 0) := by
      change position (if l.accepts 0 then .swu1 else .failure) = _
      cases l.accepts 0 <;> rfl
    rw [pos]
    exact continue_test false (l.accepts 0) a b ps pt hs ht
  by_cases h1 : i = .swu1
  · subst i
    have pos : position (Phase.advance l .swu1) = destination true (l.accepts 1) := by
      change position (if l.accepts 1 then .iso0 else .failure) = _
      cases l.accepts 1 <;> rfl
    rw [pos]
    exact continue_test true (l.accepts 1) a b ps pt hs ht
  rw [ordinary_link (l := l) live h0 h1] at ps pt
  exact ⟨s,t,[],Nat.zero_le _,⟨.nil _,ps,rfl,rfl,fun _ => rfl⟩,
    ⟨.nil _,pt,rfl,rfl,fun _ => rfl⟩⟩

#print axioms continue_test
#print axioms continue_pair

end Crypto.BlsHashToG2Point.RISCV64.Stages
