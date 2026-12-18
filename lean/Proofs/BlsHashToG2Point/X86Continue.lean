import Proofs.BlsHashToG2Point.X86BranchReplay
import Proofs.BlsHashToG2Point.X86Positions

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.X86_64.Stages

open Crypto.Baseline
open X86
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)

structure ReadyToBranch (fast : Bool) (base : Val) (auth : Authority) (s : Cpu) : Prop where
  loaded : loaded (instructions fast) base s
  code : CodeAuthority (instructions fast) base auth
  live : s.ms = none
  target : canonical (base + 278#64) = true

structure Continued (fast : Bool) (base : Val) (auth : Authority) (pos : Nat)
    (s : Cpu) (events : List Event) (t : Cpu) : Prop where
  replay : LinkedReplay (profileWrapperFamily fast base) auth s events t
  pc : t.rip = base + BitVec.ofNat 64 pos
  memory : t.mem = s.mem
  status : t.regs.get .rax = s.regs.get .rax
  registers : t.regs = s.regs
  live : t.ms = none

variable {fast : Bool} {base : Val} {auth : Authority} {s t : Cpu}

theorem continue_test (second ok : Bool)
    (a : ReadyToBranch fast base auth s) (b : ReadyToBranch fast base auth t)
    (ps : s.rip = base + BitVec.ofNat 64 (statusOffset second))
    (pt : t.rip = base + BitVec.ofNat 64 (statusOffset second))
    (hs : s.regs.get .rax = if ok then 0#64 else 10#64)
    (ht : t.regs.get .rax = if ok then 0#64 else 10#64) :
    ∃ u v e, List.length e ≤ 2 ∧ Continued fast base auth (destination second ok) s e u ∧
      Continued fast base auth (destination second ok) t e v := by

  obtain ⟨e,left,right,p,q,length⟩ := status_paired fast second s t ps pt
    a.live b.live a.loaded b.loaded a.code b.code a.target
  exact ⟨_,_,e,length.le,⟨left,branch_position p ps hs,p.memory,by rw [p.registers],p.registers,p.live⟩,
    ⟨right,branch_position q pt ht,q.memory,by rw [q.registers],q.registers,q.live⟩⟩

theorem continue_pair {l : Layout} {i : Phase} (live : 0 < i.remaining)
    (a : ReadyToBranch fast base auth s) (b : ReadyToBranch fast base auth t)
    (ps : s.rip = base + BitVec.ofNat 64 ((site i live).offset + 5))
    (pt : t.rip = base + BitVec.ofNat 64 ((site i live).offset + 5))
    (hs : i.Branch l (s.regs.get .rax)) (ht : i.Branch l (t.regs.get .rax)) :
    ∃ u v e, List.length e ≤ 2 ∧ Continued fast base auth (position (i.advance l)) s e u ∧
      Continued fast base auth (position (i.advance l)) t e v := by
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
  exact ⟨s,t,[],Nat.zero_le _,⟨.nil _,ps,rfl,rfl,rfl,a.live⟩,
    ⟨.nil _,pt,rfl,rfl,rfl,b.live⟩⟩

#print axioms continue_test
#print axioms continue_pair

end Crypto.BlsHashToG2Point.X86_64.Stages
