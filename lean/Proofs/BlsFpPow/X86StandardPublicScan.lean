import Proofs.BlsFpPow.X86PublicDigit
import Proofs.BlsFpPow.X86StandardPublicControl

namespace Crypto.BlsFpPow.X86_64.Standard

open X86
open Crypto.BlsFpPow.X86_64 (DigitSite LatchSite Latched latch_effect digit_public latch_public)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X25519.Mul.X86_64 (publicEvents)

private theorem scan_target {accelerated : Bool} {base : Val} (c : Invocation accelerated base) {s : Cpu} (pc : s.rip = base + 224#64) :
    canonical (s.rip + 27#64 + DigitSite.scan.displacement) = true := by
  rw [pc, BitVec.add_assoc, BitVec.add_assoc]
  exact (c.wrapperRights.code 319 (by cases accelerated <;> decide +kernel)).1

private def scanLatch (s : Cpu) : Cpu := execute LatchSite.scan.code (DigitSite.scan.result s)

private theorem scan_latch_pc {base : Val} {s : Cpu} (i : Fin 96)
    (pc : s.rip = base + 224#64) {e : Nat} (zero : digit e i.val = 0)
    (after : (DigitSite.scan.result s).rip = s.rip + 27#64 +
      (if DigitSite.scan.taken (digit e i.val) then DigitSite.scan.displacement else 0#64)) :
    (DigitSite.scan.result s).rip = base + BitVec.ofNat 64 251 := by
  simpa only [DigitSite.taken, zero, bne_self_eq_false, if_false, BitVec.add_zero, pc, BitVec.add_assoc] using after

private theorem scan_latch_target {accelerated : Bool} {base : Val} (c : Invocation accelerated base) {s : Cpu}
    (pc : s.rip = base + BitVec.ofNat 64 251) :
    canonical (s.rip + 6#64 + LatchSite.scan.displacement) = true := by
  rw [pc, BitVec.add_assoc, BitVec.add_assoc]
  exact (c.wrapperRights.code 224 (by cases accelerated <;> decide +kernel)).1

private theorem scan_return_pc {base : Val} {s : Cpu} {i : Fin 96}
    (pc : (DigitSite.scan.result s).rip = base + BitVec.ofNat 64 251)
    (effect : Crypto.BlsFpPow.X86_64.Latched (DigitSite.scan.result s) (scanLatch s) .scan i.val) :
    (scanLatch s).rip = base + (if i.val = 0 then 257#64 else 224#64) := by
  rw [effect.pc, pc]
  by_cases zero : i.val = 0
  · simp only [LatchSite.taken, zero, Nat.lt_irrefl, decide_false, if_false, BitVec.add_zero, if_true,
      BitVec.add_assoc]
    rfl
  · have positive : 0 < i.val := Nat.pos_of_ne_zero zero
    simp only [LatchSite.taken, positive, decide_true, if_true, zero, if_false, BitVec.add_assoc]
    rfl

private theorem scan_found {accelerated : Bool} {base : Val} (c : Invocation accelerated base) {s : Cpu} (i : Fin 96)
    (pc : s.rip = base + 224#64) (nonzero : digit c.exponentWords.value i.val ≠ 0)
    (after : (DigitSite.scan.result s).rip = s.rip + 27#64 +
      (if DigitSite.scan.taken (digit c.exponentWords.value i.val) then DigitSite.scan.displacement else 0#64))
    (frame : TableFrame c (DigitSite.scan.result s))
    (index : (DigitSite.scan.result s).regs.get .r12 = BitVec.ofNat 64 i.val)
    (digitReg : (DigitSite.scan.result s).regs.get .rax = BitVec.ofNat 64 (digit c.exponentWords.value i.val))
    (memory : (DigitSite.scan.result s).mem = s.mem) :
    ScanResult c s (DigitSite.scan.result s) (i.val + 1) := by
  have taken : (digit c.exponentWords.value i.val != 0) = true := by simp [nonzero]
  have lead : (DigitSite.scan.result s).rip = base + 319#64 := by
    rw [after]
    simp only [DigitSite.taken, taken, if_true, pc, BitVec.add_assoc, DigitSite.displacement]
    rfl
  have count : rounds c.exponentWords.value (i.val + 1) = i.val + 1 := by simp [rounds, nonzero]
  refine ⟨frame, ?_, ?_, ?_, memory⟩
  · simpa only [count, Nat.add_one_ne_zero, if_false] using lead
  · intro _
    simpa only [count, Nat.add_sub_cancel] using index
  · intro _
    simpa only [count, Nat.add_sub_cancel] using digitReg

private theorem scan_finish_zero {accelerated : Bool} {base : Val} (c : Invocation accelerated base) {s : Cpu}
    (zero : digit c.exponentWords.value 0 = 0) (pc : (scanLatch s).rip = base + 257#64)
    (frame : TableFrame c (scanLatch s)) (memory : (scanLatch s).mem = s.mem) :
    ScanResult c s (scanLatch s) (0 + 1) := by
  have done : rounds c.exponentWords.value (0 + 1) = 0 := by simp [rounds, zero]
  exact ⟨frame, by simpa [done] using pc, fun h => (h done).elim, fun h => (h done).elim, memory⟩

private theorem scan_extend_zero {accelerated : Bool} {base : Val} {c : Invocation accelerated base} {s out : Cpu} {n : Nat}
    (zero : digit c.exponentWords.value n = 0) (positive : 0 < n)
    (result : ScanResult c (scanLatch s) out (n - 1 + 1)) (memory : (scanLatch s).mem = s.mem) :
    ScanResult c s out (n + 1) := by
  have count : rounds c.exponentWords.value (n + 1) = rounds c.exponentWords.value (n - 1 + 1) := by
    rw [rounds, if_pos zero, Nat.sub_add_cancel positive]
  refine ⟨result.frame, ?_, ?_, ?_, result.memory.trans memory⟩
  · simpa only [count] using result.pc
  · simpa only [count] using result.index
  · simpa only [count] using result.digit

set_option maxRecDepth 18000 in
set_option maxHeartbeats 7500000 in
theorem scan_leading_public {accelerated : Bool} {base : Val} {a b : Invocation accelerated base} (same : SamePublic a b)
    (s t : Cpu) (n : Nat) (bound : n < 96)
    (frameS : TableFrame a s) (frameT : TableFrame b t)
    (pcS : s.rip = base + 224#64) (pcT : t.rip = base + 224#64)
    (indexS : s.regs.get .r12 = BitVec.ofNat 64 n) (indexT : t.regs.get .r12 = BitVec.ofNat 64 n)
    (codeS : loaded (instructions accelerated) base s) (codeT : loaded (instructions accelerated) base t) :
    ∃ outS outT events, events.length ≤ 10 * (n + 1) ∧
      WrapperReplay accelerated base a.authority s events outS ∧ WrapperReplay accelerated base b.authority t events outT ∧
      ScanResult a s outS (n + 1) ∧ ScanResult b t outT (n + 1) := by
  induction n using Nat.strong_induction_on generalizing s t with
  | h n ih =>
    let i : Fin 96 := ⟨n, bound⟩
    let site := DigitSite.scan
    let nextS := scanLatch s
    let nextT := scanLatch t
    obtain ⟨runS, branchS, memoryS, liveS, digitS⟩ := scan_replay_exact a frameS i indexS pcS codeS (scan_target a pcS)
    obtain ⟨runT, branchT, memoryT, liveT, digitT⟩ := scan_replay_exact b frameT i indexT pcT codeT (scan_target b pcT)
    have pointer := frameS.exponent.trans (same.exponent.trans frameT.exponent.symm)
    have trace := digit_public site i frameS.active frameT.active indexS indexT (pcS.trans pcT.symm) pointer liveS liveT
    have sharedRun : WrapperReplay accelerated base b.authority t (publicEvents site.code s) (site.result t) := trace.symm ▸ runT
    obtain ⟨afterS, keepS⟩ := DigitSite.follow_frame .scan a frameS i indexS (scan_target a pcS)
    obtain ⟨afterT, keepT⟩ := DigitSite.follow_frame .scan b frameT i indexT (scan_target b pcT)
    have inspectedCount : (publicEvents site.code s).length = 8 := (observation_count _ _).trans (by decide +kernel)
    by_cases zero : digit a.exponentWords.value n = 0
    · have zeroT : digit b.exponentWords.value n = 0 := by rw [← same.value]; exact zero
      have atLatchS := scan_latch_pc i pcS zero branchS
      have atLatchT := scan_latch_pc i pcT zeroT branchT
      have targetS := scan_latch_target a atLatchS
      have targetT := scan_latch_target b atLatchT
      have countS := keepS.trans indexS
      have countT := keepT.trans indexT
      have latchS := Crypto.BlsFpPow.X86_64.latch_effect .scan (site.result s) i liveS countS targetS
      have latchT := Crypto.BlsFpPow.X86_64.latch_effect .scan (site.result t) i liveT countT targetT
      have nextFrameS := LatchSite.follow_frame .scan a i afterS countS targetS
      have nextFrameT := LatchSite.follow_frame .scan b i afterT countT targetT
      have edgeS := replay_fragment_events (scan_latch_checked accelerated) atLatchS (runS.keeps_code a.wrapperRights codeS)
        a.wrapperRights (LatchSite.grants .scan a.authority (site.result s)) latchS.live
      have edgeT := replay_fragment_events (scan_latch_checked accelerated) atLatchT (runT.keeps_code b.wrapperRights codeT)
        b.wrapperRights (LatchSite.grants .scan b.authority (site.result t)) latchT.live
      have edgeTrace := latch_public .scan (atLatchS.trans atLatchT.symm) latchS.live latchT.live
      have pathS := runS.append edgeS
      have pathT := sharedRun.append (edgeTrace.symm ▸ edgeT)
      have nextPcS := scan_return_pc atLatchS latchS
      have nextPcT := scan_return_pc atLatchT latchT
      have latchCount : (publicEvents LatchSite.scan.code (site.result s)).length = 2 := (observation_count _ _).trans rfl
      by_cases last : n = 0
      · subst n
        refine ⟨nextS, nextT, _, ?_, pathS, pathT, ?_, ?_⟩
        · rw [List.length_append, inspectedCount, latchCount]
        · exact scan_finish_zero a zero (by simpa only [i, Fin.val_mk, if_pos rfl] using nextPcS)
            nextFrameS (latchS.memory.trans memoryS)
        · exact scan_finish_zero b zeroT (by simpa only [i, Fin.val_mk, if_pos rfl] using nextPcT)
            nextFrameT (latchT.memory.trans memoryT)
      · have positive : 0 < n := Nat.pos_of_ne_zero last
        have advanceS := LatchSite.next_index .scan i liveS countS targetS positive
        have advanceT := LatchSite.next_index .scan i liveT countT targetT positive
        obtain ⟨outS, outT, more, size, restS, restT, resultS, resultT⟩ := ih (n - 1) (by omega)
          nextS nextT (by omega) nextFrameS nextFrameT
          (by simpa only [i, Fin.val_mk, if_neg last] using nextPcS)
          (by simpa only [i, Fin.val_mk, if_neg last] using nextPcT)
          advanceS advanceT (pathS.keeps_code a.wrapperRights codeS) (pathT.keeps_code b.wrapperRights codeT)
        refine ⟨outS, outT, _, ?_, pathS.append restS, pathT.append restT,
          scan_extend_zero zero positive resultS (latchS.memory.trans memoryS),
          scan_extend_zero zeroT positive resultT (latchT.memory.trans memoryT)⟩
        rw [List.length_append, List.length_append, inspectedCount]
        have lastCount : (publicEvents LatchSite.scan.code (DigitSite.scan.result s)).length = 2 :=
          (observation_count _ _).trans rfl
        rw [lastCount]
        omega
    · have nonzeroT : digit b.exponentWords.value n ≠ 0 := by rw [← same.value]; exact zero
      refine ⟨site.result s, site.result t, _, ?_, runS, sharedRun,
        scan_found a i pcS zero branchS afterS (keepS.trans indexS) digitS memoryS,
        scan_found b i pcT nonzeroT branchT afterT (keepT.trans indexT) digitT memoryT⟩
      rw [inspectedCount]
      omega

end Crypto.BlsFpPow.X86_64.Standard
