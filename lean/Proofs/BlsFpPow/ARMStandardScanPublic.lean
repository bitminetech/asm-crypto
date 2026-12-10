import Proofs.BlsFpPow.ARMStandardScan
import Proofs.BlsFpPow.ARMStandardDigitPublic
import Proofs.AES128CTR.ARM64PublicFragment

namespace Crypto.BlsFpPow.ARM64.Standard

open Crypto.BlsFpPow.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ChaCha20.ARM64 (execute)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem scan_latch_paired {base : Word} {s t : State}
    (pcS : s.pc = base + 176#64) (pcT : t.pc = base + 176#64)
    (codeS : (imageAt base .wrapper).CodeLoaded s.mem) (codeT : (imageAt base .wrapper).CodeLoaded t.mem)
    (liveS : (runDecoded scanLatch s).status = .Running) (liveT : (runDecoded scanLatch t).status = .Running)
    (stack : s.sp = t.sp) (index : s.readReg64 .x21 = t.readReg64 .x21) :
    ∃ events, events.length = 2 ∧ LinkedExecution (imageAt base) s events (runDecoded scanLatch s) ∧
      LinkedExecution (imageAt base) t events (runDecoded scanLatch t) := by
  have bytes : Checked 176 scanLatch := by decide +kernel
  obtain ⟨_, replayS, pathS⟩ := wrapper_fragment bytes pcS codeS liveS
  obtain ⟨_, replayT, pathT⟩ := wrapper_fragment bytes pcT codeT liveT
  have known : Crypto.AES128CTR.ARM64.PublicRegisters [21#5] s t := by
    refine ⟨pcS.trans pcT.symm, stack, ?_⟩
    intro r member
    simp only [List.mem_singleton] at member
    subst r
    exact index
  have trace := (Crypto.AES128CTR.ARM64.replay_public replayS replayT known (by intro h; contradiction) (by decide +kernel)).1
  exact ⟨_, replayS.event_count, pathS, trace.symm ▸ pathT⟩

structure ScanStart (base : Word) (s : State) (e : Nat) (i : Fin 96) : Prop where
  pc : s.pc = base + 152#64
  live : s.status = .Running
  code : (imageAt base .wrapper).CodeLoaded s.mem
  counter : s.readReg64 .x21 = BitVec.ofNat 64 i.val
  exponent : EncodedExponent s e

private def selected (s : State) := execute DigitSite.scan.test (runDecoded inspect s)
private def advanceScan (s : State) := runDecoded scanLatch (selected s)

private structure ScanStep (s t : State) : Prop where
  memory : t.mem = s.mem
  stack : t.sp = s.sp
  destination : t.readReg64 .x19 = s.readReg64 .x19
  exponent : t.readReg64 .x20 = s.readReg64 .x20
  status : t.status = s.status

private theorem ScanStep.close {base : Word} {s t out : State} {e i j : Nat}
    (head : ScanStep s t) (later : ScanResult base t out e j) (roundCount : rounds e i = rounds e j) :
    ScanResult base s out e i := by
  refine ⟨?_, ?_, ?_, later.memory.trans head.memory, later.stack.trans head.stack,
    later.destination.trans head.destination, later.exponent.trans head.exponent, later.status.trans head.status⟩
  · rw [roundCount]; exact later.pc
  · rw [roundCount]; exact later.index
  · rw [roundCount]; exact later.digit

private theorem select_scan {base : Word} {s : State} {e : Nat} {i : Fin 96} (start : ScanStart base s e i) :
    (selected s).pc = base + BitVec.ofNat 64 (DigitSite.scan.next (digit e i.val)) ∧
    (selected s).readReg64 .x21 = BitVec.ofNat 64 i.val ∧
    (selected s).readReg64 .x22 = BitVec.ofNat 64 (digit e i.val) ∧ ScanStep s (selected s) := by
  have access := start.exponent.atDigit i
  obtain ⟨_, checked, pc, memory, stack, status⟩ :=
    DigitSite.scan.path_observed e i start.pc start.code start.live start.counter access.1 access.2
  refine ⟨pc, (DigitSite.scan.registers _ .x21).trans (checked.index.trans start.counter),
    (DigitSite.scan.registers _ .x22).trans checked.value, ⟨memory, stack, ?_, ?_, status⟩⟩
  · exact (DigitSite.scan.registers _ .x19).trans checked.result
  · exact (DigitSite.scan.registers _ .x20).trans checked.address

private theorem advance_scan {base : Word} {s : State} {e : Nat} {i : Fin 96}
    (start : ScanStart base s e i) (zero : digit e i.val = 0) :
    (selected s).pc = base + 176#64 ∧ (advanceScan s).pc = (if i.val = 0 then base + 184#64 else base + 152#64) ∧
    (0 < i.val → (advanceScan s).readReg64 .x21 = BitVec.ofNat 64 (i.val - 1)) ∧ ScanStep s (advanceScan s) := by
  obtain ⟨pc, counter, _, before⟩ := select_scan start
  have atLatch : (selected s).pc = base + 176#64 := by simpa only [DigitSite.next, zero, if_true] using pc
  have advanced := scan_progress (selected s) i counter
  refine ⟨atLatch, ?_, ?_, ⟨advanced.2.2.1.trans before.memory,
    (scan_latch_registers _ .sp (by decide)).trans before.stack,
    (scan_latch_registers _ .x19 (by decide)).trans before.destination,
    (scan_latch_registers _ .x20 (by decide)).trans before.exponent, advanced.2.2.2.trans before.status⟩⟩
  · have jumped := advanced.1
    change (advanceScan s).pc = _ at jumped
    rw [jumped, atLatch]
    by_cases done : i.val = 0
    · simp [done, BitVec.add_assoc]
    · have positive := Nat.pos_of_ne_zero done
      simp only [done, positive, if_true, if_false]
      bv_omega
  · intro positive
    have step := advanced.2.1
    change (advanceScan s).readReg64 .x21 = _ at step
    rw [step, counter]
    have full : i.val - 1 + 1 = i.val := Nat.sub_add_cancel positive
    calc
      BitVec.ofNat 64 i.val - 1#64 = BitVec.ofNat 64 (i.val - 1 + 1) - 1#64 := by rw [full]
      _ = _ := by rw [BitVec.ofNat_add, BitVec.add_sub_cancel]

private theorem scan_result_of_step {base : Word} {s t : State} {e n : Nat} (step : ScanStep s t)
    (pc : t.pc = base + (if rounds e n = 0 then 184#64 else 224#64))
    (index : rounds e n ≠ 0 → t.readReg64 .x21 = BitVec.ofNat 64 (rounds e n - 1))
    (value : rounds e n ≠ 0 → t.readReg64 .x22 = BitVec.ofNat 64 (digit e (rounds e n - 1))) :
    ScanResult base s t e n := ⟨pc, index, value, step.memory, step.stack, step.destination, step.exponent, step.status⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6500000 in
theorem scan_paired {base : Word} {e : Nat} (n : Nat) (bound : n < 96) {s t : State}
    (startS : ScanStart base s e ⟨n, bound⟩) (startT : ScanStart base t e ⟨n, bound⟩)
    (stack : s.sp = t.sp) (pointer : s.readReg64 .x20 = t.readReg64 .x20) :
    ∃ outS outT events, events.length ≤ 8 * (n + 1) ∧
      LinkedExecution (imageAt base) s events outS ∧ LinkedExecution (imageAt base) t events outT ∧
      ScanResult base s outS e (n + 1) ∧ ScanResult base t outT e (n + 1) := by
  induction n using Nat.strong_induction_on generalizing s t with
  | h n earlier =>
    let i : Fin 96 := ⟨n, bound⟩
    have readS := startS.exponent.atDigit i
    have readT := startT.exponent.atDigit i
    have known : DigitPublic s t i := ⟨stack, pointer, startS.counter, startT.counter⟩
    obtain ⟨front, inspectedCount, headS, headT⟩ := DigitSite.scan.paired e i startS.pc startT.pc startS.code startT.code
      known startS.live startT.live readS.1 readT.1 readS.2 readT.2
    obtain ⟨chosenS, ixS, valueS, stateS⟩ := select_scan startS
    obtain ⟨chosenT, ixT, valueT, stateT⟩ := select_scan startT
    by_cases zero : digit e n = 0
    · obtain ⟨latchS, pcS, nextIndexS, stepS⟩ := advance_scan startS zero
      obtain ⟨latchT, pcT, nextIndexT, stepT⟩ := advance_scan startT zero
      have sameSP := stateS.stack.trans (stack.trans stateT.stack.symm)
      obtain ⟨latch, latchCount, nextS, nextT⟩ := scan_latch_paired latchS latchT (headS.keeps_code startS.code)
        (headT.keeps_code startT.code) (stepS.status.trans startS.live) (stepT.status.trans startT.live)
        sameSP (ixS.trans ixT.symm)
      have first := headS.append nextS
      have second := headT.append nextT
      by_cases done : n = 0
      · have atZero : digit e 0 = 0 := by simpa only [done] using zero
        refine ⟨advanceScan s, advanceScan t, front ++ latch, ?_, first, second, scan_result_of_step stepS ?_ ?_ ?_,
          scan_result_of_step stepT ?_ ?_ ?_⟩
        · rw [List.length_append, inspectedCount, latchCount, done]
        · simpa [rounds, atZero, done] using pcS
        · simp [rounds, atZero, done]
        · simp [rounds, atZero, done]
        · simpa [rounds, atZero, done] using pcT
        · simp [rounds, atZero, done]
        · simp [rounds, atZero, done]
      · have pos := Nat.pos_of_ne_zero done
        have smaller : n - 1 < n := by omega
        have fits := smaller.trans bound
        have startNextS : ScanStart base (advanceScan s) e ⟨n - 1, fits⟩ :=
          ⟨by simpa [done] using pcS, stepS.status.trans startS.live, first.keeps_code startS.code,
            nextIndexS pos, startS.exponent.keep stepS.memory stepS.exponent⟩
        have startNextT : ScanStart base (advanceScan t) e ⟨n - 1, fits⟩ :=
          ⟨by simpa [done] using pcT, stepT.status.trans startT.live, second.keeps_code startT.code,
            nextIndexT pos, startT.exponent.keep stepT.memory stepT.exponent⟩
        obtain ⟨outS, outT, tail, remaining, restS, restT, endS, endT⟩ := earlier (n - 1) smaller fits startNextS startNextT
          (stepS.stack.trans (stack.trans stepT.stack.symm)) (stepS.exponent.trans (pointer.trans stepT.exponent.symm))
        have count : rounds e (n + 1) = rounds e (n - 1 + 1) := by rw [rounds, if_pos zero, Nat.sub_add_cancel pos]
        refine ⟨outS, outT, (front ++ latch) ++ tail, ?_, first.append restS, second.append restT,
          stepS.close endS count, stepT.close endT count⟩
        simp only [List.length_append, inspectedCount, latchCount]
        omega
    · refine ⟨selected s, selected t, front, ?_, headS, headT, scan_result_of_step stateS ?_ ?_ ?_,
        scan_result_of_step stateT ?_ ?_ ?_⟩
      · omega
      · simpa [DigitSite.next, rounds, zero] using chosenS
      · intro _; simpa [rounds, zero] using ixS
      · intro _; simpa [rounds, zero] using valueS
      · simpa [DigitSite.next, rounds, zero] using chosenT
      · intro _; simpa [rounds, zero] using ixT
      · intro _; simpa [rounds, zero] using valueT

end Crypto.BlsFpPow.ARM64.Standard
