import Proofs.BlsFpPow.ARMStandardRoundBodyPublic
import Proofs.AES128CTR.ARM64PublicFragment

namespace Crypto.BlsFpPow.ARM64.Standard
open Arm64
open Crypto.Poly1305 (Word)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.AES128CTR.ARM64 (PublicRegisters replay_public)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpPow.ARM64 (latch_registers index_decreases)
open Crypto.Kzg.FrInverse.ARM64 (decrement counter_latch)
open EthLib.Cryptography.Bls (Fp)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem round_latch_paired {base : Word} {s t : State}
    (pcS : s.pc = base + 428#64) (pcT : t.pc = base + 428#64)
    (codeS : (imageAt base .wrapper).CodeLoaded s.mem) (codeT : (imageAt base .wrapper).CodeLoaded t.mem)
    (liveS : (runDecoded roundLatch s).status = .Running) (liveT : (runDecoded roundLatch t).status = .Running)
    (stack : s.sp = t.sp) (index : s.readReg64 .x21 = t.readReg64 .x21) :
    ∃ events, events.length = 2 ∧ LinkedExecution (imageAt base) s events (runDecoded roundLatch s) ∧
      LinkedExecution (imageAt base) t events (runDecoded roundLatch t) := by
  have bytes : Checked 428 roundLatch := by decide +kernel
  obtain ⟨_, nativeS, pathS⟩ := wrapper_fragment bytes pcS codeS liveS
  obtain ⟨_, nativeT, pathT⟩ := wrapper_fragment bytes pcT codeT liveT
  have known : PublicRegisters [21#5] s t := by
    refine ⟨pcS.trans pcT.symm, stack, ?_⟩
    intro r member
    simp only [List.mem_singleton] at member
    subst r
    exact index
  have trace := (replay_public nativeS nativeT known (by intro h; contradiction) (by decide +kernel)).1
  exact ⟨_, nativeS.event_count, pathS, trace.symm ▸ pathT⟩

private theorem latch_entry {base : Word} {c : Invocation base} {s mid : State} {a : Fp} {left n : Nat}
    (entry : RoundEntry c s a left n) (positive : 0 < left) (fits : left ≤ 96)
    (work : WorkingMemory c mid) (live : mid.status = .Running) (pc : mid.pc = base + 428#64)
    (value : (readWords mid.mem (slot c.cpu 0).base).value = powerValue a (n * 16 + digit c.exponentWords.value (left - 1)))
    (table : ∀ j : Fin 16, 0 < j.val → (readWords mid.mem (slot c.cpu (tableSlot j)).base).value = powerValue a j.val)
    (r19 : mid.readReg64 .x19 = s.readReg64 .x19) (r20 : mid.readReg64 .x20 = s.readReg64 .x20)
    (r21 : mid.readReg64 .x21 = s.readReg64 .x21) :
    (runDecoded roundLatch mid).status = .Running ∧
      RoundEntry c (runDecoded roundLatch mid) a (left - 1) (n * 16 + digit c.exponentWords.value (left - 1)) := by
  let i : Fin 96 := ⟨left - 1, by omega⟩
  have index : mid.readReg64 .x21 = BitVec.ofNat 64 i.val := r21.trans (entry.index (Nat.ne_of_gt positive))
  let out := runDecoded roundLatch mid
  have effect := counter_latch mid ⟨i.val, by have := i.isLt; omega⟩ 152#64 index
  have activeOut : out.status = .Running := effect.2.2.2.trans live
  have memory : out.mem = mid.mem := effect.2.2.1
  have sp : out.sp = mid.sp := latch_registers mid .GE (-152#64) .sp (by decide)
  have exp : out.readReg64 .x20 = mid.readReg64 .x20 := latch_registers mid .GE (-152#64) .x20 (by decide)
  refine ⟨activeOut, ⟨?_, activeOut, ?_, ?_, (latch_registers mid .GE (-152#64) .x19 (by decide)).trans (r19.trans entry.destination), exp.trans (r20.trans entry.address), ?_, ?_⟩⟩
  · exact work.move memory sp
  · have branch := effect.1
    change out.pc = _ at branch
    rw [branch, pc]
    by_cases done : left - 1 = 0
    · simp [i, done, BitVec.add_assoc]
    · have p : 0 < left - 1 := Nat.pos_of_ne_zero done
      simp only [i, done, p, if_true, if_false]
      bv_omega
  · intro more
    have decreased : out.readReg64 .x21 = mid.readReg64 .x21 - 1#64 := effect.2.1
    rw [decreased, index]
    exact index_decreases i.val (Nat.pos_of_ne_zero more)
  · rw [memory]; exact value
  · intro j pos
    rw [memory]; exact table j pos

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem round_paired {base : Word} {c d : Invocation base} {s t : State} {a b : Fp} {left n : Nat}
    (first : RoundEntry c s a left n) (second : RoundEntry d t b left n) (positive : 0 < left) (fits : left ≤ 96)
    (codeS : (imageAt base .wrapper).CodeLoaded s.mem) (codeT : (imageAt base .wrapper).CodeLoaded t.mem)
    (mulS : (imageAt base .product).CodeLoaded s.mem) (mulT : (imageAt base .product).CodeLoaded t.mem)
    (stack : c.cpu.sp = d.cpu.sp) (address : (exponentArea c.cpu).base = (exponentArea d.cpu).base)
    (exponent : c.exponentWords.value = d.exponentWords.value) :
    ∃ outS outT events, events.length ≤ 2319 ∧ LinkedExecution (imageAt base) s events outS ∧
      LinkedExecution (imageAt base) t events outT ∧
      RoundEntry c outS a (left - 1) (n * 16 + digit c.exponentWords.value (left - 1)) ∧
      RoundEntry d outT b (left - 1) (n * 16 + digit d.exponentWords.value (left - 1)) := by
  obtain ⟨u, v, early, count, one, two, workS, workT, liveS, liveT, pcS, pcT, valS, valT,
    tableS, tableT, s19, t19, s20, t20, s21, t21⟩ :=
    round_body_paired first second positive fits codeS codeT mulS mulT stack address exponent
  obtain ⟨activeS, entryS⟩ := latch_entry first positive fits workS liveS pcS valS tableS s19 s20 s21
  obtain ⟨activeT, entryT⟩ := latch_entry second positive fits workT liveT pcT valT tableT t19 t20 t21
  have sameStack : u.sp = v.sp := workS.stack.trans ((congrArg (· - 912#64) stack).trans workT.stack.symm)
  have sameIndex : u.readReg64 .x21 = v.readReg64 .x21 :=
    s21.trans ((first.index (Nat.ne_of_gt positive)).trans ((second.index (Nat.ne_of_gt positive)).symm.trans t21.symm))
  obtain ⟨late, lateCount, three, four⟩ :=
    round_latch_paired pcS pcT (one.keeps_code codeS) (two.keeps_code codeT) activeS activeT sameStack sameIndex
  refine ⟨_, _, early ++ late, ?_, one.append three, two.append four, entryS, entryT⟩
  rw [List.length_append, lateCount]; omega

end Crypto.BlsFpPow.ARM64.Standard
