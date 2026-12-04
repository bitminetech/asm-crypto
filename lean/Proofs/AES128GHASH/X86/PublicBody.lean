import Proofs.AES128GHASH.X86.PublicTail

namespace AES128GHASH.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event)

structure PublicArguments (s t : Cpu) : Prop where
  state : s.regs.get .rdi = t.regs.get .rdi
  key : s.regs.get .rsi = t.regs.get .rsi
  source : s.regs.get .rdx = t.regs.get .rdx
  length : count s = count t
  stack : s.regs.get .rsp = t.regs.get .rsp

structure PublicBody (s t : Cpu) : Prop where
  source : s.regs.get .rdx = t.regs.get .rdx
  length : count s = count t
  stack : s.regs.get .rsp = t.regs.get .rsp

set_option maxRecDepth 8192 in
theorem body_public {base : Val} {a b : Authority} {s t outS outT : Cpu}
    {eventsS eventsT : List Event} (pcS : s.rip = base + 0x2b#64) (pcT : t.rip = base + 0x2b#64)
    (targets : TargetAddresses base) (liveS : s.ms = none) (liveT : t.ms = none)
    (dfS : s.flags.df = false) (dfT : t.flags.df = false)
    (pub : PublicBody s t)
    (apart : ∀ i < (count s).toNat, 16 ≤ (s.regs.get .rdx + BitVec.ofNat 64 i - s.regs.get .rsp).toNat)
    (left : Replay base a s (bodyCode (count s).toNat) eventsS outS)
    (right : Replay base b t (bodyCode (count t).toNat) eventsT outT) : eventsS = eventsT := by
  let size := (count s).toNat
  let n := size / 16
  let r := size % 16
  have same := congrArg BitVec.toNat pub.length
  have divide : size = 16 * n + r := by dsimp [n, r]; omega
  have enoughS : 16 * n ≤ (count s).toNat := by change 16 * n ≤ size; omega
  have enoughT : 16 * n ≤ (count t).toNat := by rw [← same]; exact enoughS
  have left' : Replay base a s (fullProgram n ++ if r = 0 then [] else tailCode r) eventsS outS := left
  have right' : Replay base b t (fullProgram n ++ if r = 0 then [] else tailCode r) eventsT outT := by
    rw [← pub.length] at right
    exact right
  by_cases empty : r = 0
  · rw [if_pos empty, List.append_nil] at left' right'
    exact full_blocks_public pcS pcT targets liveS liveT pub.source n enoughS enoughT left' right'
  · rw [if_neg empty] at left' right'
    obtain ⟨prefixS, restS, joinS, firstS, lastS⟩ := left'.split
    obtain ⟨prefixT, restT, joinT, firstT, lastT⟩ := right'.split
    have sameFirst := full_blocks_public pcS pcT targets liveS liveT pub.source n enoughS enoughT firstS firstT
    rw [execute_full_program] at lastS lastT
    let u := runFullBlocks s n
    let v := runFullBlocks t n
    have progressS : FullProgress s u n := full_blocks_progress pcS targets liveS n enoughS
    have progressT : FullProgress t v n := full_blocks_progress pcT targets liveT n enoughT
    have short : r < 16 := Nat.mod_lt _ (by decide)
    have remS : (count u).toNat = r := by rw [progressS.remaining]; change size - 16 * n = r; omega
    have remT : (count v).toNat = r := by rw [progressT.remaining, ← same]; change size - 16 * n = r; omega
    have lenS : count u = BitVec.ofNat 64 r := by
      apply BitVec.eq_of_toNat_eq
      rw [remS, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have lenT : count v = BitVec.ofNat 64 r := by
      apply BitVec.eq_of_toNat_eq
      rw [remT, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have stack : u.regs.get .rsp = v.regs.get .rsp := by
      rw [progressS.frame .rsp (by simp [loopRegs]), progressT.frame .rsp (by simp [loopRegs]), pub.stack]
    have cursor : u.regs.get .rdx = v.regs.get .rdx := by
      rw [progressS.cursor, progressT.cursor, pub.source]
    have restApart : ∀ i < r, 16 ≤ (u.regs.get .rdx + BitVec.ofNat 64 i - u.regs.get .rsp).toNat := by
      intro i inside
      rw [progressS.cursor, BitVec.add_assoc, ← BitVec.ofNat_add, progressS.frame .rsp (by simp [loopRegs])]
      exact apart _ (by change 16 * n + i < size; omega)
    have sameRest := tail_public (progressS.pc.trans pcS) (progressT.pc.trans pcT) targets
      progressS.live progressT.live (progressS.direction.trans dfS) (progressT.direction.trans dfT)
      stack cursor r (by omega) short lenS lenT restApart lastS lastT
    rw [joinS, joinT, sameFirst, sameRest]

#print axioms body_public
end AES128GHASH.X86_64
