import Proofs.Ed25519PublicKey.X86CallerPowerResultMath

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.X25519.Invert (exponent)
open Crypto.X25519.Add (FieldElement)
open EthLib.Base.ByteOrder (ofLE)

structure PowerLoopReferenceInputs (windows : Bool) (root : Val) (auth : Authority)
    (s : Cpu) (x : FieldElement) : Prop where
  initial : PowerLoopStart (imageBase windows root .fieldPower) (powerEntered s)
  memory : PowerMultiplyMemory (imageBase windows root .fieldPower) auth (powerEntered s)
  table : PowerCallerExponent auth (powerEntered s)
  one : ofLE (powerAccumulator (powerEntered s)) = 1
  x : fieldAt (powerEntered s) ((powerEntered s).regs.get .rsp) = x

private theorem referenceRoundFromLoop {windows root auth s x}
    (input : PowerLoopReferenceInputs windows root auth s x) (j : Fin 255) :
    PowerRoundMath (imageBase windows root .fieldPower)
      (powerPrefix (imageBase windows root .fieldPower) s j.val) (exponentRound j) := by
  let state := powerPrefix (imageBase windows root .fieldPower) s j.val
  have loop := callerPowerLoop_fromStart input.initial input.memory input.table j.val (by have := j.isLt; omega)
  have code := input.memory.follow loop.path loop.stack
  have table := input.table.follow loop.path loop.exponent
  have pc : state.rip = imageBase windows root .fieldPower + 96#64 := by
    simpa only [if_pos j.isLt] using loop.pc
  have count : state.regs.get .r12 = BitVec.ofNat 64 (exponentRound j).val := by
    simpa only [if_pos j.isLt] using loop.counter
  exact callerPowerRound_math (exponentRound j) code table pc loop.live count

private theorem powerLoop_matchesInput {windows root auth s x}
    (input : PowerLoopReferenceInputs windows root auth s x) (n : Nat) (valid : n ≤ 255) :
    let state := powerPrefix (imageBase windows root .fieldPower) s n
    fieldAt state (state.regs.get .rsp) = x := by
  induction n with
  | zero => exact input.x
  | succ n ih =>
    let j : Fin 255 := ⟨n, by omega⟩
    exact (referenceRoundFromLoop input j).kept.trans (ih (by omega))

set_option maxRecDepth 8192 in
theorem callerPowerLoop_reference {windows root auth s x}
    (input : PowerLoopReferenceInputs windows root auth s x) :
    PowerMathPlacement (imageBase windows root .fieldPower) s x := by
  refine ⟨input.one, fun i => (referenceRoundFromLoop input i).square, ?_,
    fun i => (referenceRoundFromLoop input i).probe, fun i => (referenceRoundFromLoop input i).skipped,
    fun i => (referenceRoundFromLoop input i).latch⟩
  intro i yes
  have product := (referenceRoundFromLoop input i).product yes
  rw [powerLoop_matchesInput input i.val (by have := i.isLt; omega)] at product
  exact product

end Crypto.Ed25519.PublicKey.X86_64
