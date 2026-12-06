import Proofs.Ed25519PublicKey.X86CallerPowerRound

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline

structure CallerPowerLoop (windows : Bool) (root : Val) (auth : Authority) (s : Cpu) (n : Nat) : Prop where
  path : LinkedPath windows root auth (powerEntered s) (powerPrefix (imageBase windows root .fieldPower) s n)
  placements : ∀ j : Fin 255, j.val < n →
    PowerRoundPlacement (imageBase windows root .fieldPower) auth (powerPrefix (imageBase windows root .fieldPower) s j.val)
  live : (powerPrefix (imageBase windows root .fieldPower) s n).ms = none
  pc : (powerPrefix (imageBase windows root .fieldPower) s n).rip =
    imageBase windows root .fieldPower + (if n < 255 then 96#64 else 162#64)
  stack : (powerPrefix (imageBase windows root .fieldPower) s n).regs.get .rsp = (powerEntered s).regs.get .rsp
  output : (powerPrefix (imageBase windows root .fieldPower) s n).regs.get .rbx = (powerEntered s).regs.get .rbx
  exponent : (powerPrefix (imageBase windows root .fieldPower) s n).regs.get .r13 = (powerEntered s).regs.get .r13
  counter : (powerPrefix (imageBase windows root .fieldPower) s n).regs.get .r12 =
    if n < 255 then BitVec.ofNat 64 (254 - n) else -1#64

structure PowerLoopStart (base : Val) (s : Cpu) : Prop where
  pc : s.rip = base + 96#64
  live : s.ms = none
  counter : s.regs.get .r12 = 254#64

private theorem powerCounter_next (n : Nat) (hn : n < 255) :
    BitVec.ofNat 64 (254 - n) - 1#64 = if n + 1 < 255 then BitVec.ofNat 64 (254 - (n + 1)) else -1#64 := by
  by_cases before : n + 1 < 255
  · rw [if_pos before, show 1#64 = BitVec.ofNat 64 1 from rfl,
      BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega)]
    have normal : 254 - n - 1 = 254 - (n + 1) := by omega
    rw [normal]
  · have done : n = 254 := by omega
    subst n
    rfl

attribute [local irreducible] powerRound powerEntered powerBeforeLatch

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem callerPowerLoop_fromStart {windows root auth s}
    (initial : PowerLoopStart (imageBase windows root .fieldPower) (powerEntered s))
    (memory : PowerMultiplyMemory (imageBase windows root .fieldPower) auth (powerEntered s))
    (table : PowerCallerExponent auth (powerEntered s)) (n : Nat) (fit : n ≤ 255) :
    CallerPowerLoop windows root auth s n := by
  let base := imageBase windows root .fieldPower
  induction n with
  | zero =>
    exact ⟨⟨[], .nil _⟩, fun _ notEarlier => False.elim (Nat.not_lt_zero _ notEarlier), initial.live,
      initial.pc, rfl, rfl, rfl, initial.counter⟩
  | succ n ih =>
    let current := powerPrefix base s n
    have before : n < 255 := by omega
    let index : Fin 255 := ⟨254 - n, by omega⟩
    have earlier := ih (by omega)
    have location : current.rip = base + 96#64 := by simpa only [if_pos before] using earlier.pc
    have count : current.regs.get .r12 = BitVec.ofNat 64 index.val := by simpa only [if_pos before] using earlier.counter
    have step : CallerPowerRound windows root auth current index := by
      exact callerPowerRound_fromMemory index (memory.follow earlier.path earlier.stack)
        (table.follow earlier.path earlier.exponent) location earlier.live count
    have branch : 0 < index.val ↔ n + 1 < 255 := by dsimp [index]; omega
    have rip : (powerPrefix base s (n + 1)).rip = base + (if n + 1 < 255 then 96#64 else 162#64) := by
      change (powerRound base current).rip = _
      rw [step.pc]
      simp only [branch]
      rfl
    have nextIndex : (powerPrefix base s (n + 1)).regs.get .r12 =
        if n + 1 < 255 then BitVec.ofNat 64 (254 - (n + 1)) else -1#64 := by
      change (powerRound base current).regs.get .r12 = _
      rw [step.counter]
      exact powerCounter_next n before
    refine ⟨earlier.path.trans step.path, ?_, step.live, rip, step.stack.trans earlier.stack,
      step.output.trans earlier.output, step.table.trans earlier.exponent, nextIndex⟩
    intro j hit
    by_cases old : j.val < n
    · exact earlier.placements j old
    · have jn : j.val = n := by omega
      rw [jn]
      exact step.placement

end Crypto.Ed25519.PublicKey.X86_64
