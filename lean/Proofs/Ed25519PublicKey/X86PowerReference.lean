import Proofs.Ed25519PublicKey.X86PowerBranch
import Proofs.Ed25519PublicKey.X86FieldResults

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.X25519.Add (FieldElement)
open Crypto.X25519.Mul (RepresentsProduct)
open Crypto.X25519.Invert (exponent exponentWord ProductChain)
open EthLib.Base.ByteOrder (ofLE)

def powerAccumulator (s : Cpu) := fieldAt s (s.regs.get .rsp + 32#64)

structure SquareBindings (s : Cpu) : Prop where
  x : fieldAt (powerSquareEntry s) ((powerSquareEntry s).regs.get .rsi) = powerAccumulator s
  y : fieldAt (powerSquareEntry s) ((powerSquareEntry s).regs.get .rdx) = powerAccumulator s
  dst : (powerSquareEntry s).regs.get .rdi = (powerSquared s).regs.get .rsp + 32#64

structure ProductBindings (s : Cpu) (original : FieldElement) : Prop where
  x : fieldAt (powerProductEntry s) ((powerProductEntry s).regs.get .rsi) = powerAccumulator (powerSquared s)
  y : fieldAt (powerProductEntry s) ((powerProductEntry s).regs.get .rdx) = original
  dst : (powerProductEntry s).regs.get .rdi = (powerProducted s).regs.get .rsp + 32#64

structure ExponentProbeBindings (base : Val) (s : Cpu) (i : Fin 255) : Prop where
  pc : (powerSquared s).rip = base + 116#64
  live : (powerSquared s).ms = none
  index : (powerSquared s).regs.get .r12 = BitVec.ofNat 64 i.val
  table : (powerSquared s).mem.readSize .q (powerLimbAddress (powerSquared s) i.val) = exponentWord (i.val / 64)
  target : canonical (base + 156#64) = true

def exponentRound (i : Fin 255) : Fin 255 := ⟨254 - i.val, by omega⟩

structure PowerMathPlacement (base : Val) (s : Cpu) (original : FieldElement) : Prop where
  initial : ofLE (powerAccumulator (powerEntered s)) = 1
  square : ∀ i : Fin 255, SquareBindings (powerPrefix base s i.val)
  product : ∀ i : Fin 255, exponent.testBit (exponentRound i).val = true →
    ProductBindings (powerPrefix base s i.val) original
  probe : ∀ i : Fin 255, ExponentProbeBindings base (powerPrefix base s i.val) (exponentRound i)
  skipped : ∀ i : Fin 255, powerAccumulator (powerProbed (powerPrefix base s i.val)) =
    powerAccumulator (powerSquared (powerPrefix base s i.val))
  latch : ∀ i : Fin 255, let before := powerBeforeLatch base (powerPrefix base s i.val)
    before.ms = none ∧ canonical (before.rip - 60#64) = true

private def exponentPrefix (i : Nat) := exponent / 2 ^ (255 - i)

private theorem exponentPrefix_parent (i : Nat) (bound : i < 255) : exponentPrefix i = exponentPrefix (i + 1) / 2 := by
  unfold exponentPrefix
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]
  congr 2
  omega

private theorem exponentPrefix_bit (i : Nat) : exponent.testBit (254 - i) = decide (exponentPrefix (i + 1) % 2 = 1) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  unfold exponentPrefix
  have same : 255 - (i + 1) = 254 - i := by omega
  rw [same]

set_option maxRecDepth 8192 in
theorem power_latch_keeps_accumulator (s : Cpu) (live : s.ms = none) (canonicalPC : canonical (s.rip - 60#64) = true) :
    powerAccumulator (run powerLatchCode s) = powerAccumulator s := by
  let decrement := Crypto.X25519.Invert.X86_64.decrement
  let updated := step decrement s
  have effect := Crypto.X25519.Invert.X86_64.decrement_effect s live
  have active : updated.ms = none := (congrArg Cpu.ms effect).trans live
  have branchPC : updated.rip + 2#64 + (-66#64) = s.rip - 60#64 := by
    rw [show updated.rip = _ from congrArg Cpu.rip effect, BitVec.add_assoc, BitVec.add_assoc, BitVec.sub_eq_add_neg]
    rfl
  have target : canonical (updated.rip + 2#64 + (-66#64)) = true := branchPC.symm ▸ canonicalPC
  have code : run powerLatchCode s = step ⟨.jcc .ge (-66#64), 2⟩ updated := rfl
  rw [code, step_jcc _ _ active (fun _ => target)]
  have sp : updated.regs.get .rsp = s.regs.get .rsp := by
    change (step decrement s).regs.get .rsp = _
    rw [effect, Regs.get_set_ne _ _ _ _ (by decide)]
  have mem : updated.mem = s.mem := by
    change (step decrement s).mem = _
    rw [effect]
  have same (pc : Val) : powerAccumulator (updated.setRip pc) = powerAccumulator s := by
    unfold powerAccumulator fieldAt Crypto.X25519.Add.X86_64.memoryWords
    change (Crypto.X25519.Add.X86_64.memoryWords updated (updated.regs.get .rsp + 32#64)).bytes =
      (Crypto.X25519.Add.X86_64.memoryWords s (s.regs.get .rsp + 32#64)).bytes
    unfold Crypto.X25519.Add.X86_64.memoryWords
    rw [sp, mem]
  exact same _

attribute [local irreducible] run powerPrefix

private theorem poweredState (base : Val) (s : Cpu) (n : Nat) :
    powerPrefix base s (n + 1) = run powerLatchCode (powerBeforeLatch base (powerPrefix base s n)) := by
  rw [powerPrefix]
  rfl

attribute [local irreducible] powerSquared powerProducted

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem powerPrefix_reference {base authority s original}
    (place : PowerPlacement base authority s) (math : PowerMathPlacement base s original) (n : Nat) (bound : n ≤ 255) :
    ProductChain original n (exponentPrefix n) (powerAccumulator (powerPrefix base s n)) := by
  induction n with
  | zero =>
    unfold powerPrefix
    exact .initial math.initial
  | succ n ih =>
    let i : Fin 255 := ⟨n, by omega⟩
    let mid := powerPrefix base s n
    have ready : PowerRoundPlacement base authority mid := place.round i
    have square := math.square i
    have squaredResult := (fieldMul_result ready.square).reference
    have same : RepresentsProduct (powerAccumulator mid) (powerAccumulator mid) (powerAccumulator (powerSquared mid)) := by
      rw [show Crypto.ChaCha20.X86_64.execute (fieldOperations .mul) (powerSquareEntry mid) = powerSquared mid by
        unfold powerSquared; rfl] at squaredResult
      change RepresentsProduct (fieldAt (powerSquareEntry mid) ((powerSquareEntry mid).regs.get .rsi))
        (fieldAt (powerSquareEntry mid) ((powerSquareEntry mid).regs.get .rdx))
        (fieldAt (powerSquared mid) ((powerSquareEntry mid).regs.get .rdi)) at squaredResult
      rw [square.x, square.y, square.dst] at squaredResult
      exact squaredResult
    have converted := ih (by omega)
    rw [exponentPrefix_parent n (by omega)] at converted
    have safe := math.latch i
    have next : powerAccumulator (powerPrefix base s (n + 1)) = powerAccumulator (powerBeforeLatch base mid) := by
      rw [poweredState]
      exact power_latch_keeps_accumulator _ safe.1 safe.2
    rw [next]
    have probe := math.probe i
    have branch : takesProduct base mid ↔ exponentPrefix (n + 1) % 2 = 1 := by
      rw [powerRound_takesProduct base mid (exponentRound i) probe.pc probe.live probe.index probe.table probe.target]
      change exponent.testBit (254 - n) = true ↔ _
      rw [exponentPrefix_bit, decide_eq_true_eq]
    by_cases odd : exponentPrefix (n + 1) % 2 = 1
    · have taken := branch.mpr odd
      have observed := (powerRound_takesProduct base mid (exponentRound i) probe.pc probe.live
        probe.index probe.table probe.target).mp taken
      have product := math.product i observed
      have leaf := (fieldMul_result (ready.product taken)).reference
      have result : RepresentsProduct (powerAccumulator (powerSquared mid)) original (powerAccumulator (powerProducted mid)) := by
        rw [show Crypto.ChaCha20.X86_64.execute (fieldOperations .mul) (powerProductEntry mid) = powerProducted mid by
          unfold powerProducted; rfl] at leaf
        change RepresentsProduct (fieldAt (powerProductEntry mid) ((powerProductEntry mid).regs.get .rsi))
          (fieldAt (powerProductEntry mid) ((powerProductEntry mid).regs.get .rdx))
          (fieldAt (powerProducted mid) ((powerProductEntry mid).regs.get .rdi)) at leaf
        rw [product.x, product.y, product.dst] at leaf
        exact leaf
      rw [powerBeforeLatch, if_pos taken]
      exact .squareMultiply converted odd same result
    · have skipped := fun h => odd (branch.mp h)
      rw [powerBeforeLatch, if_neg skipped, show powerAccumulator (powerProbed mid) = _ from math.skipped i]
      exact .square converted (by omega) same

end Crypto.Ed25519.PublicKey.X86_64
