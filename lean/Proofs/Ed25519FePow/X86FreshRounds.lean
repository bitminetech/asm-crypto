import Proofs.Ed25519FePow.X86FreshRound

namespace Crypto.Ed25519.FePow.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)
open Crypto.Poly1305.X86_64 (loaded)
open Crypto.X25519.Add (FieldElement)
open Crypto.X86_64 (Event)
open Crypto.X25519.Mul.X86_64 (publicEvents)

structure RoundResult (base : Val) (i : Fin 255) (e : Nat) (s t : Cpu) : Prop where
  pc : t.rip = base + (if 0 < i.val then 96#64 else 204#64)
  live : t.ms = none
  stack : t.regs.get .rsp = s.regs.get .rsp
  counter : t.regs.get .r12 = BitVec.ofNat 64 i.val - 1#64
  table : t.regs.get .r13 = s.regs.get .r13
  output : t.regs.get .rbx = s.regs.get .rbx
  value : accumulator t =
    let sq := Crypto.Ed25519.FeMul.reference (accumulator s) (accumulator s)
    if e.testBit i.val then Crypto.Ed25519.FeMul.reference sq (original s) else sq
  input : original t = original s
  kept : ∀ p, RoundPreserved s p → t.mem.read p = s.mem.read p

attribute [local irreducible] joined mulOutput

theorem run_round_observed {base : Val} {c : Call base} {i : Fin 255} {s : Cpu} (start : RoundStart c i s) :
    LinkedReplay base c.auth s
      (joinedEvents (exponentValue c.cpu) i s ++ publicEvents powerLatchCode (joined base s))
      (round base s) ∧ RoundResult base i (exponentValue c.cpu) s (round base s) := by
  let j := joined base s
  let t := round base s
  obtain ⟨first, h, _⟩ := run_joined_observed start
  have text := (show Path base c.auth s j from ⟨_, first⟩).keepsCode c.wrapperCode start.wrapper
  have target : canonical (j.rip - 102#64) = true := by
    rw [h.pc, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    exact c.wrapCanonical 96 (by decide +kernel)
  obtain ⟨pc, regs, mem, live⟩ := latch_effect j i h.live h.counter target
  have tailPath := latch_observed c j i h.pc h.live text h.counter
  have stack : t.regs.get .rsp = j.regs.get .rsp := by
    change (execute powerLatchCode j).regs.get .rsp = _
    rw [regs, Regs.get_set_ne _ _ _ _ (by decide : GPR.r12 ≠ .rsp)]
  have inputSame : original t = original s := by
    unfold original
    rw [stack, h.stack]
    apply field_eq_of_bytes
    intro k
    change (execute powerLatchCode j).mem.read _ = _
    rw [mem]
    exact h.kept _ (preserved_original s k)
  refine ⟨first.append tailPath, ⟨?_, live, stack.trans h.stack, ?_, ?_, ?_, ?_, inputSame, ?_⟩⟩
  · change (execute powerLatchCode j).rip = _
    rw [pc, h.pc]
    by_cases more : 0 < i.val <;>
      simp only [more, if_true, if_false, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
  · change (execute powerLatchCode j).regs.get .r12 = _
    rw [regs, Regs.get_set_same, h.counter]
  · change (execute powerLatchCode j).regs.get .r13 = _
    rw [regs, Regs.get_set_ne _ _ _ _ (by decide : GPR.r12 ≠ .r13)]
    exact h.table
  · change (execute powerLatchCode j).regs.get .rbx = _
    rw [regs, Regs.get_set_ne _ _ _ _ (by decide : GPR.r12 ≠ .rbx)]
    exact h.output
  · unfold accumulator
    rw [stack]
    have eq : fieldAt t (j.regs.get .rsp + 32#64) = accumulator j := by
      apply field_eq_of_bytes
      intro k
      change (execute powerLatchCode j).mem.read _ = _
      rw [mem]
    exact eq.trans h.value
  · intro p away
    change (execute powerLatchCode j).mem.read p = _
    rw [mem]
    exact h.kept p away

theorem run_round {base : Val} {c : Call base} {i : Fin 255} {s : Cpu} (start : RoundStart c i s) :
    Path base c.auth s (round base s) ∧ RoundResult base i (exponentValue c.cpu) s (round base s) :=
  ⟨⟨_, (run_round_observed start).1⟩, (run_round_observed start).2⟩

private theorem excludedStack {base : Val} {c : Call base} {s : Cpu}
    (stack : s.regs.get .rsp = localStack c.cpu) (p : Val)
    (away : ¬(stackArea c.cpu).Contains p) : RoundPreserved s p := by
  have part (off n : Nat) (fits : off + n ≤ (stackArea c.cpu).bytes) :
      n ≤ (p - ((stackArea c.cpu).base + BitVec.ofNat 64 off)).toNat := by
    let r := regionSlice (stackArea c.cpu) off n
    have extent := regionSlice_valid (stackArea c.cpu) off n c.stackValid fits
    exact caller_outside_delta r extent p (fun h => away (regionSlice_inside _ _ _ c.stackValid fits p h))
  refine ⟨?_, ?_, ?_⟩
  · rw [stack, localStack, BitVec.add_sub_cancel]
    simpa using part 0 80 (by change 80 ≤ 232; decide)
  · rw [stack, localStack, BitVec.add_assoc]
    exact part 112 32 (by change 144 ≤ 232; decide)
  · rw [stack, localStack, BitVec.add_assoc]
    exact part 144 32 (by change 176 ≤ 232; decide)

private theorem exponent_after {base : Val} {c : Call base} {s t : Cpu} {i : Fin 255}
    (start : RoundStart c i s) (result : RoundResult base i (exponentValue c.cpu) s t) (j : Fin 4) :
    t.mem.readSize .q ((exponentArea c.cpu).base + BitVec.ofNat 64 (8 * j.val)) =
      exponentWord (exponentValue c.cpu) j.val := by
  refine (Mem.readN_congr _ _ _ 8 (fun k valid => ?_)).trans (start.exponent j)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have inside := caller_region_contains_offset _ c.exponentValid (8 * j.val + k)
    (by have := j.isLt; change 8 * j.val + k < 32; omega)
  exact result.kept _ (excludedStack start.stack _ (fun h => c.stackExponent _ ⟨h, inside⟩))

def iterate (base : Val) (s : Cpu) : Nat → Cpu
  | 0 => s
  | n + 1 => round base (iterate base s n)

/-- The exact loop from its first multiplication site to the output store site. -/
structure Iteration {base : Val} (c : Call base) (s : Cpu) (n : Nat) : Prop where
  path : Path base c.auth s (iterate base s n)
  live : (iterate base s n).ms = none
  pc : (iterate base s n).rip = base + (if n < 255 then 96#64 else 204#64)
  stack : (iterate base s n).regs.get .rsp = localStack c.cpu
  counter : n < 255 → (iterate base s n).regs.get .r12 = BitVec.ofNat 64 (254 - n)
  table : (iterate base s n).regs.get .r13 = (exponentArea c.cpu).base
  output : (iterate base s n).regs.get .rbx = s.regs.get .rbx
  input : original (iterate base s n) = original s
  value : accumulator (iterate base s n) =
    foldedRounds (original s) n (exponentPrefix (exponentValue c.cpu) n)
  exponent : ∀ j : Fin 4, (iterate base s n).mem.readSize .q
    ((exponentArea c.cpu).base + BitVec.ofNat 64 (8 * j.val)) = exponentWord (exponentValue c.cpu) j.val
  kept : ∀ p, RoundPreserved s p → (iterate base s n).mem.read p = s.mem.read p

set_option maxHeartbeats 1200000 in
theorem iterate_exact {base : Val} {c : Call base} {s : Cpu} (start : RoundStart c 254 s)
    (one : accumulator s = EthLib.Base.ByteOrder.toLE 32 1) (n : Nat) (bound : n ≤ 255) :
    Iteration c s n := by
  induction n with
  | zero =>
    exact ⟨⟨[], .nil _⟩, start.live, start.pc, start.stack, fun _ => start.counter, start.exponentAddress,
      rfl, rfl, one, start.exponent, fun _ _ => rfl⟩
  | succ n ih =>
    let p := iterate base s n
    let i : Fin 255 := ⟨254 - n, by omega⟩
    let e := exponentValue c.cpu
    have more : n < 255 := by omega
    have h := ih (by omega)
    have placement : RoundStart c i p := ⟨by simpa [more] using h.pc, h.stack, h.live,
      h.path.keepsCode c.wrapperCode start.wrapper,
      h.path.keepsCode c.multiplierCode start.multiplier, h.table, h.counter more, h.exponent⟩
    obtain ⟨path, effect⟩ := run_round placement
    refine ⟨h.path.trans path, effect.live, ?_, effect.stack.trans h.stack, ?_,
      effect.table.trans h.table, effect.output.trans h.output, effect.input.trans h.input, ?_,
      exponent_after placement effect, ?_⟩
    · change (round base p).rip = _
      rw [effect.pc]
      have branch : (0 < i.val) = (n + 1 < 255) := propext ⟨fun h => by
        change 0 < 254 - n at h; omega, fun h => by change 0 < 254 - n; omega⟩
      simp only [branch]
    · intro next
      change (round base p).regs.get .r12 = _
      rw [effect.counter]
      change BitVec.ofNat 64 (254 - n) - BitVec.ofNat 64 1 = _
      have count : 254 - n = (254 - (n+1)) + 1 := by omega
      rw [count, BitVec.ofNat_add, BitVec.add_sub_cancel]
    · change accumulator (round base p) = _
      rw [effect.value, h.value, h.input, foldedRounds, ← exponentPrefix_parent e n more]
      change (if e.testBit (254 - n) then _ else _) =
        (if exponentPrefix e (n + 1) % 2 = 1 then _ else _)
      simp only [exponentPrefix_bit, decide_eq_true_eq]
      rfl
    · intro addr outside
      have stack : p.regs.get .rsp = s.regs.get .rsp := h.stack.trans start.stack.symm
      have keep : RoundPreserved p addr :=
        ⟨by rw [stack]; exact outside.scratch, by rw [stack]; exact outside.acc, by rw [stack]; exact outside.square⟩
      exact (effect.kept addr keep).trans (h.kept addr outside)

theorem Iteration.next_start {base : Val} {c : Call base} {s : Cpu} {n : Nat} (h : Iteration c s n)
    (start : RoundStart c 254 s) (more : n < 255) :
    RoundStart c ⟨254 - n, by omega⟩ (iterate base s n) :=
  ⟨by simpa only [more, if_true] using h.pc, h.stack, h.live, h.path.keepsCode c.wrapperCode start.wrapper,
    h.path.keepsCode c.multiplierCode start.multiplier, h.table, h.counter more, h.exponent⟩

theorem publicEvents_length (code : List Instr) (s : Cpu) :
    (publicEvents code s).length = code.length := by
  induction code generalizing s with
  | nil => rfl
  | cons i tail ih => simp only [publicEvents, List.length_cons, ih]

theorem round_events_bound (e : Nat) (i : Fin 255) (s : Cpu) (base : Val) :
    (joinedEvents e i s ++ publicEvents powerLatchCode (joined base s)).length ≤ 400 := by
  unfold joinedEvents
  cases bit : e.testBit i.val <;>
    simp only [List.length_append, publicEvents_length, bit, Bool.false_eq_true, if_true, if_false] <;>
    decide +kernel

theorem iterate_paired {base : Val} {c d : Call base} {s t : Cpu}
    (a : RoundStart c 254 s) (b : RoundStart d 254 t)
    (one : accumulator s = EthLib.Base.ByteOrder.toLE 32 1)
    (one' : accumulator t = EthLib.Base.ByteOrder.toLE 32 1)
    (stack : localStack c.cpu = localStack d.cpu)
    (exponentAddress : (exponentArea c.cpu).base = (exponentArea d.cpu).base)
    (exponent : exponentValue c.cpu = exponentValue d.cpu)
    (n : Nat) (bound : n ≤ 255) :
    ∃ seen : List Event, seen.length ≤ 400*n ∧
      LinkedReplay base c.auth s seen (iterate base s n) ∧
      LinkedReplay base d.auth t seen (iterate base t n) := by
  induction n with
  | zero => exact ⟨[], by decide, .nil _, .nil _⟩
  | succ n ih =>
    obtain ⟨seen, count, p, q⟩ := ih (by omega)
    have more : n < 255 := by omega
    have next := (iterate_exact a one n (by omega)).next_start a more
    have next' := (iterate_exact b one' n (by omega)).next_start b more
    obtain ⟨stepA, _⟩ := run_round_observed next
    obtain ⟨stepB, _⟩ := run_round_observed next'
    have body := joined_events_eq next next' (next.stack.trans (stack.trans next'.stack.symm))
      exponentAddress exponent
    have jf := (run_joined_observed next).2.1
    have jg := (run_joined_observed next').2.1
    have latch := latch_events_eq jf.live jg.live (jf.pc.trans jg.pc.symm)
    rw [← body, ← latch] at stepB
    refine ⟨_, ?_, p.append stepA, q.append stepB⟩
    rw [List.length_append]
    have size := round_events_bound (exponentValue c.cpu) ⟨254 - n, by omega⟩ (iterate base s n) base
    omega

end Crypto.Ed25519.FePow.X86_64
