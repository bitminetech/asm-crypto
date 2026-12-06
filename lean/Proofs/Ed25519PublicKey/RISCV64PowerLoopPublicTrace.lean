import Proofs.Ed25519PublicKey.RISCV64PowerRoundPublicTrace

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Reg Instruction)
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.X25519.Add (FieldElement)

private def carried (r : Reg) : Prop := r = 8#5 ∨ r = 9#5 ∨ r = 18#5

private theorem squareKeeps (s : CPU) (r : Reg) (held : carried r) : (powerSquareEntry s).reg r = s.reg r := by
  rcases held with rfl | rfl | rfl <;>
    simp (config := {decide := true}) [powerSquareEntry, squareCall, execute, Op.step,
      Crypto.Poly1305.RISCV64.scalar, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Instruction.step, CPU.reg, CPU.put, CPU.advance]

private theorem productKeeps (s : CPU) (r : Reg) (held : carried r) : (powerProductEntry s).reg r = s.reg r := by
  rcases held with rfl | rfl | rfl <;>
    simp (config := {decide := true}) [powerProductEntry, productCall, execute, Op.step,
      Crypto.Poly1305.RISCV64.scalar, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Instruction.step, CPU.reg, CPU.put, CPU.advance]

private theorem carriedField {r : Reg} (held : carried r) : fieldKeeps r := by
  rcases held with rfl | rfl | rfl <;> decide

private theorem squaredKeeps (s : CPU) (g : PowerRoundGeometry s) (r : Reg) (held : carried r) :
    (powerSquared s).reg r = s.reg r :=
  ((field_result .mul _ g.squareEven).registers r (carriedField held)).trans (squareKeeps s r held)

private theorem probeKeeps (s : CPU) (r : Reg) (held : carried r) : (exponentProbe s).reg r = s.reg r := by
  have view := exponentProbe_effect s
  rcases held with rfl | rfl | rfl
  · exact view.target
  · exact view.counter
  · exact view.exponent

private theorem powerSelected_keeps (s : CPU) (g : PowerRoundGeometry s) (r : Reg) (held : carried r) :
    (powerSelected s).reg r = (powerSquared s).reg r := by
  have probe := probeKeeps (powerSquared s) r held
  by_cases takes : exponentBit (powerSquared s) = true
  · unfold powerSelected
    rw [if_pos takes]
    exact ((field_result .mul _ (g.productEven takes)).registers r (carriedField held)).trans
      ((productKeeps (powerProbeResult s) r held).trans probe)
  · unfold powerSelected
    rw [if_neg takes]
    exact probe

private theorem latchKeeps (s : CPU) (r : Reg) (held : r = 8#5 ∨ r = 18#5) :
    (exponentAdvance s).reg r = s.reg r := by
  let mid := (s.advance 2).put 9#5 (s.reg 9#5 + (-1#64))
  change ((Crypto.AES128CTR.RISCV64.Op.branchNonnegative 9#5 (-46#64)).step mid).reg r = _
  simp only [Crypto.AES128CTR.RISCV64.Op.step]
  split <;> rcases held with rfl | rfl <;> simp (config := {decide := true}) [mid, CPU.reg, CPU.put, CPU.advance]

private theorem iterationKeeps (s : CPU) (g : PowerRoundGeometry s) (r : Reg) (held : r = 8#5 ∨ r = 18#5) :
    (powerIteration s).reg r = s.reg r := by
  have carry : carried r := held.elim Or.inl (fun h => .inr (.inr h))
  exact (latchKeeps (powerSelected s) r held).trans ((powerSelected_keeps s g r carry).trans (squaredKeeps s g r carry))

theorem powerLoop_keeps (s : CPU) (n : Nat) (r : Reg) (held : r = 8#5 ∨ r = 18#5)
    (rounds : ∀ i < n, PowerRoundGeometry (powerLoop s i)) :
    (powerLoop s n).reg r = s.reg r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact (iterationKeeps (powerLoop s n) (rounds n (by omega)) r held).trans
      (ih (fun i hi => rounds i (by omega)))

structure PowerLoopPublicMatch (s t : CPU) : Prop where
  pc : s.pc = t.pc
  stack : s.reg 2#5 = t.reg 2#5
  output : s.reg 8#5 = t.reg 8#5
  exponent : s.reg 18#5 = t.reg 18#5

set_option maxRecDepth 8192 in
private theorem powerNextMatch {s t : CPU} (i : Fin 255) (gs : PowerRoundGeometry s) (gt : PowerRoundGeometry t)
    (is : PowerProbePublicInput (powerSquared s) i) (it : PowerProbePublicInput (powerSquared t) i)
    (same : PowerLoopPublicMatch s t) (selected : (powerSelected s).pc = (powerSelected t).pc) :
    PowerLoopPublicMatch (powerIteration s) (powerIteration t) := by
  have indexS := (powerSelected_keeps s gs 9#5 (.inr (.inl rfl))).trans is.index
  have indexT := (powerSelected_keeps t gt 9#5 (.inr (.inl rfl))).trans it.index
  have nextS := (exponentAdvance_effect (powerSelected s) i indexS).1
  have nextT := (exponentAdvance_effect (powerSelected t) i indexT).1
  have pc : (powerIteration s).pc = (powerIteration t).pc :=
    nextS.trans ((congrArg (· + (if 0 < i.val then -44#64 else 6#64)) selected).trans nextT.symm)
  exact ⟨pc,
    (powerIteration_products s gs).stack.trans (same.stack.trans (powerIteration_products t gt).stack.symm),
    (iterationKeeps s gs 8#5 (.inl rfl)).trans (same.output.trans (iterationKeeps t gt 8#5 (.inl rfl)).symm),
    (iterationKeeps s gs 18#5 (.inr rfl)).trans (same.exponent.trans (iterationKeeps t gt 18#5 (.inr rfl)).symm)⟩

set_option maxRecDepth 8192 in
theorem powerLoop_sailTracePublic_count {s t : CPU} {a b : BorrowScope} {baseS baseT : FieldElement}
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem)
    (start : PowerLoopPublicMatch s t) (n : Nat) (bound : n ≤ 255)
    (ps : ∀ i < 255, PowerIterationPlacement (powerLoop s i))
    (pt : ∀ i < 255, PowerIterationPlacement (powerLoop t i))
    (ms : PowerReferenceInput s baseS) (mt : PowerReferenceInput t baseT) :
    ∃ es, BorrowedSailTrace a.protected s es (powerLoop s n) ∧
      BorrowedSailTrace b.protected t es (powerLoop t n) ∧ PowerLoopPublicMatch (powerLoop s n) (powerLoop t n) ∧ es.length ≤ n * 8256 := by
  induction n with
  | zero => exact ⟨[], .nil _, .nil _, start, Nat.le_refl 0⟩
  | succ n ih =>
    have within : n < 255 := by omega
    let i : Fin 255 := ⟨254 - n, by omega⟩
    obtain ⟨_, prevS, prevT, same, before⟩ := ih (by omega)
    have gs := ms.round n within
    have gt := mt.round n within
    have is : PowerProbePublicInput (powerSquared (powerLoop s n)) i := ⟨ms.index n within, ms.constant n within⟩
    have it : PowerProbePublicInput (powerSquared (powerLoop t n)) i := ⟨mt.index n within, mt.constant n within⟩
    have table := (squaredKeeps (powerLoop s n) gs 18#5 (.inr (.inr rfl))).trans
      (same.exponent.trans (squaredKeeps (powerLoop t n) gt 18#5 (.inr (.inr rfl))).symm)
    obtain ⟨_, stepS, stepT, selected, after⟩ := powerIteration_sailTracePublic_count i (ps n within) (pt n within)
      (rs.preserved prevS.permissions) (rt.preserved prevT.permissions) same.pc same.stack gs gt is it table
    exact ⟨_, prevS.append stepS, prevT.append stepT, powerNextMatch i gs gt is it same selected, by simp only [List.length_append]; omega⟩

set_option maxRecDepth 8192 in
theorem powerLoop_sailTracePublic {s t : CPU} {a b : BorrowScope} {baseS baseT : FieldElement}
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem)
    (start : PowerLoopPublicMatch s t) (n : Nat) (bound : n ≤ 255)
    (ps : ∀ i < 255, PowerIterationPlacement (powerLoop s i))
    (pt : ∀ i < 255, PowerIterationPlacement (powerLoop t i))
    (ms : PowerReferenceInput s baseS) (mt : PowerReferenceInput t baseT) :
    ∃ es, BorrowedSailTrace a.protected s es (powerLoop s n) ∧
      BorrowedSailTrace b.protected t es (powerLoop t n) ∧ PowerLoopPublicMatch (powerLoop s n) (powerLoop t n) := by
  obtain ⟨es, a', b', done, _⟩ := powerLoop_sailTracePublic_count rs rt start n bound ps pt ms mt
  exact ⟨es, a', b', done⟩

end Crypto.Ed25519.PublicKey.RISCV64
