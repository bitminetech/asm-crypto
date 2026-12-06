import Proofs.Ed25519PublicKey.X86PowerRoundPublicTrace

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.X25519.Add (FieldElement)

structure PowerRoundPublicMatch (s t : Cpu) : Prop where
  pc : s.rip = t.rip
  sp : s.regs.get .rsp = t.regs.get .rsp
  liveS : s.ms = none
  liveT : t.ms = none
  table : (powerSquared s).regs.get .r13 = (powerSquared t).regs.get .r13
  probedStack : (powerProbed s).regs.get .rsp = (powerProbed t).regs.get .rsp

set_option maxRecDepth 8192 in
theorem powerPrefix_linkedTracePublic_count {windows base a b s t} {inputS inputT : FieldElement}
    (ps : PowerPlacement (imageBase windows base .fieldPower) a s)
    (pt : PowerPlacement (imageBase windows base .fieldPower) b t)
    (ms : PowerMathPlacement (imageBase windows base .fieldPower) s inputS)
    (mt : PowerMathPlacement (imageBase windows base .fieldPower) t inputT)
    (same : ∀ i : Fin 255, PowerRoundPublicMatch
      (powerPrefix (imageBase windows base .fieldPower) s i.val)
      (powerPrefix (imageBase windows base .fieldPower) t i.val))
    (n : Nat) (bound : n ≤ 255) :
    ∃ events,
      LinkedReplay windows base a (powerEntered s) events (powerPrefix (imageBase windows base .fieldPower) s n) ∧
      LinkedReplay windows base b (powerEntered t) events (powerPrefix (imageBase windows base .fieldPower) t n) ∧ events.length ≤ n * 8256 := by
  induction n with
  | zero => exact ⟨[], .nil _, .nil _, Nat.le_refl 0⟩
  | succ n ih =>
    let i : Fin 255 := ⟨n, by omega⟩
    obtain ⟨_, frontS, frontT, before⟩ := ih (by omega)
    have data := same i
    obtain ⟨_, roundS, roundT, after⟩ := powerRound_linkedTracePublic_count (exponentRound i) (ps.round i) (pt.round i)
      (ms.probe i) (mt.probe i) data.pc data.sp data.liveS data.liveT data.table data.probedStack
      (ms.latch i).1 (mt.latch i).1
    exact ⟨_, frontS.append roundS, frontT.append roundT, by simp only [List.length_append]; omega⟩

set_option maxRecDepth 8192 in
theorem powerPrefix_linkedTracePublic {windows base a b s t} {inputS inputT : FieldElement}
    (ps : PowerPlacement (imageBase windows base .fieldPower) a s)
    (pt : PowerPlacement (imageBase windows base .fieldPower) b t)
    (ms : PowerMathPlacement (imageBase windows base .fieldPower) s inputS)
    (mt : PowerMathPlacement (imageBase windows base .fieldPower) t inputT)
    (same : ∀ i : Fin 255, PowerRoundPublicMatch
      (powerPrefix (imageBase windows base .fieldPower) s i.val)
      (powerPrefix (imageBase windows base .fieldPower) t i.val))
    (n : Nat) (bound : n ≤ 255) :
    ∃ events,
      LinkedReplay windows base a (powerEntered s) events (powerPrefix (imageBase windows base .fieldPower) s n) ∧
      LinkedReplay windows base b (powerEntered t) events (powerPrefix (imageBase windows base .fieldPower) t n) := by
  obtain ⟨es, a', b', _⟩ := powerPrefix_linkedTracePublic_count ps pt ms mt same n bound
  exact ⟨es, a', b'⟩

end Crypto.Ed25519.PublicKey.X86_64
