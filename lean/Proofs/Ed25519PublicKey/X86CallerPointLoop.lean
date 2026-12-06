import Proofs.Ed25519PublicKey.X86CallerPointRound
import Proofs.Ed25519PublicKey.X86CallerPointEntry

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline

structure CallerPointLoop (windows : Bool) (root : Val) (auth : Authority) (s : Cpu) (n : Nat) : Prop where
  native : LinkedPath windows root auth (mulEntered s) (mulPrefix s n)
  placements : ∀ j : Fin 256, j.val < n →
    MulRoundPlacement (imageBase windows root .pointMul) auth (mulPrefix s j.val)
  live : (mulPrefix s n).ms = none
  rip : (mulPrefix s n).rip = imageBase windows root .pointMul + (if n < 256 then 363#64 else 470#64)
  rsp : (mulPrefix s n).regs.get .rsp = (mulEntered s).regs.get .rsp
  scalar : (mulPrefix s n).regs.get .rbp = (mulEntered s).regs.get .rbp
  output : (mulPrefix s n).regs.get .rbx = (mulEntered s).regs.get .rbx
  counter : (mulPrefix s n).regs.get .r12 = if n < 256 then BitVec.ofNat 64 (255 - n) else -1#64

private theorem pointCounter_next (n : Nat) (hn : n < 256) :
    BitVec.ofNat 64 (255 - n) - 1#64 = if n + 1 < 256 then BitVec.ofNat 64 (255 - (n + 1)) else -1#64 := by
  by_cases before : n + 1 < 256
  · rw [if_pos before, show 1#64 = BitVec.ofNat 64 1 from rfl,
      BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega)]
    have normal : 255 - n - 1 = 255 - (n + 1) := by omega
    rw [normal]
  · have done : n = 255 := by omega
    subst n
    rfl

attribute [local irreducible] mulRound mulAdded mulDoubled mulEntered

structure PointLoopStart (base : Val) (s : Cpu) : Prop where
  pc : s.rip = base + 363#64
  live : s.ms = none
  counter : s.regs.get .r12 = 255#64

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem callerPointLoop_fromStart {windows root auth s}
    (initial : PointLoopStart (imageBase windows root .pointMul) (mulEntered s))
    (images : CallerRoundImages windows root auth (mulEntered s))
    (frame : PointRoundStack auth (mulEntered s))
    (scalar : FieldReadBytes auth ((mulEntered s).regs.get .rbp) 32)
    (coeff : PointRoundCoefficient .addition (imageBase windows root .pointMul) auth (mulEntered s))
    (n : Nat) (fit : n ≤ 256) : CallerPointLoop windows root auth s n := by
  induction n with
  | zero =>
    exact ⟨⟨[], .nil _⟩, fun _ h => False.elim (Nat.not_lt_zero _ h), initial.live, initial.pc,
      rfl, rfl, rfl, initial.counter⟩
  | succ n ih =>
    let mid := mulPrefix s n
    have before : n < 256 := by omega
    let index : Fin 256 := ⟨255 - n, by omega⟩
    have earlier := ih (by omega)
    have location : mid.rip = imageBase windows root .pointMul + 363#64 := by
      simpa only [if_pos before] using earlier.rip
    have nextIndex : mid.regs.get .r12 = BitVec.ofNat 64 index.val := by
      simpa only [if_pos before] using earlier.counter
    have step := callerPointRound_fromMemory index (images.follow earlier.native) (frame.follow earlier.rsp)
      earlier.live location nextIndex (earlier.scalar.symm ▸ scalar) (coeff.follow earlier.rsp)
    have branch : 0 < index.val ↔ n + 1 < 256 := by dsimp [index]; omega
    have rip : (mulPrefix s (n + 1)).rip =
        imageBase windows root .pointMul + (if n + 1 < 256 then 363#64 else 470#64) := by
      change (mulRound mid).rip = _
      rw [step.next]
      simp only [branch]
    have counter : (mulPrefix s (n + 1)).regs.get .r12 =
        if n + 1 < 256 then BitVec.ofNat 64 (255 - (n + 1)) else -1#64 := by
      change (mulRound mid).regs.get .r12 = _
      rw [step.counter, nextIndex]
      exact pointCounter_next n before
    refine ⟨earlier.native.trans step.path, ?_, step.live, rip, step.stack.trans earlier.rsp,
      step.scalar.trans earlier.scalar, step.output.trans earlier.output, counter⟩
    intro j covered
    by_cases old : j.val < n
    · exact earlier.placements j old
    · have jn : j.val = n := by omega
      rw [jn]
      exact step.placement

theorem callerPointLoop_fromMemory {windows root auth s}
    (initial : PointMulEntryProof (imageBase windows root .pointMul) auth s)
    (images : CallerRoundImages windows root auth (mulEntered s))
    (frame : PointRoundStack auth (mulEntered s))
    (scalar : FieldReadBytes auth ((mulEntered s).regs.get .rbp) 32)
    (coeff : PointRoundCoefficient .addition (imageBase windows root .pointMul) auth (mulEntered s))
    (n : Nat) (fit : n ≤ 256) : CallerPointLoop windows root auth s n :=
  callerPointLoop_fromStart ⟨initial.pc, initial.live, initial.counter⟩ images frame scalar coeff n fit

end Crypto.Ed25519.PublicKey.X86_64
