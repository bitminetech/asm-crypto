import Proofs.BlsFpPow.ARMStandardScanEntryPublic
import Proofs.BlsFpPow.ARMStandardFirstPublic
import Proofs.BlsFpPow.ARMStandardZeroPublic
import Proofs.BlsFpPow.ARMStandardRoundsPublic
import Proofs.BlsFpPow.ARMStandardNonzero

namespace Crypto.BlsFpPow.ARM64.Standard
open Arm64
open Crypto.Poly1305 (Word)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpPow.ARM64 (ScanResult fold_initial_digit)
open EthLib.Cryptography.Bls (Fp)

private structure Scanned {base : Word} (c : Invocation base) (s : State) (a : Fp) : Prop where
  work : WorkingMemory c s
  live : s.status = .Running
  pc : s.pc = base + (if rounds c.exponentWords.value 96 = 0 then 184#64 else 224#64)
  index : rounds c.exponentWords.value 96 ≠ 0 → s.readReg64 .x21 = BitVec.ofNat 64 (rounds c.exponentWords.value 96 - 1)
  digit : rounds c.exponentWords.value 96 ≠ 0 → s.readReg64 .x22 = BitVec.ofNat 64 (digit c.exponentWords.value (rounds c.exponentWords.value 96 - 1))
  destination : s.readReg64 .x19 = (outputArea c.cpu).base
  address : s.readReg64 .x20 = (exponentArea c.cpu).base
  table : ∀ j : Fin 16, (readWords s.mem (slot c.cpu (tableSlot j)).base).value = powerValue a j.val

private theorem scanned_context {base : Word} {c : Invocation base} {s out : State} {a : Fp}
    (table : TableAt c s a 16) (scan : ScanResult base (scanEntry s) out c.exponentWords.value 96) : Scanned c out a := by
  obtain ⟨_, sp, mem, status, _, dst, exp⟩ := scan_enter_fields s
  have memory := scan.memory.trans mem
  refine ⟨table.work.move memory (scan.stack.trans sp), scan.status.trans (status.trans table.live),
    scan.pc, scan.index, scan.digit, scan.destination.trans (dst.trans table.destination),
    scan.exponent.trans (exp.trans table.address), ?_⟩
  intro j
  rw [memory]
  exact table.entries j j.isLt

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem from_table_paired {base : Word} {c d : Invocation base} {s t : State} {a b : Fp}
    (left : TableAt c s a 16) (right : TableAt d t b 16)
    (codeS : (imageAt base .wrapper).CodeLoaded s.mem) (codeT : (imageAt base .wrapper).CodeLoaded t.mem)
    (mulS : (imageAt base .product).CodeLoaded s.mem) (mulT : (imageAt base .product).CodeLoaded t.mem)
    (stack : c.cpu.sp = d.cpu.sp) (address : (exponentArea c.cpu).base = (exponentArea d.cpu).base)
    (exponent : c.exponentWords.value = d.exponentWords.value) :
    ∃ outS outT events, events.length ≤ 223394 ∧ LinkedExecution (imageAt base) s events outS ∧
      LinkedExecution (imageAt base) t events outT ∧
      RoundEntry c outS a 0 c.exponentWords.value ∧ RoundEntry d outT b 0 d.exponentWords.value := by
  obtain ⟨u, v, early, count, one, two, scanS, scanT⟩ := scan_entry_paired left right codeS codeT stack address exponent
  have ctxS := scanned_context left scanS
  have ctxT := scanned_context right scanT
  have wcS := one.keeps_code codeS
  have wcT := two.keeps_code codeT
  have mcS := one.keeps_code mulS
  have mcT := two.keeps_code mulT
  by_cases nonzero : rounds c.exponentWords.value 96 ≠ 0
  · let below := rounds c.exponentWords.value 96 - 1
    have fits : below < 96 := by have h := rounds_le c.exponentWords.value 96; unfold below; omega
    let i : Fin 96 := ⟨below, fits⟩
    let chosen : Fin 16 := ⟨digit c.exponentWords.value below, digit_bound _ _⟩
    have atS : u.pc = base + 224#64 := by simpa only [nonzero, if_false] using ctxS.pc
    have atT : v.pc = base + 224#64 := by simpa only [← exponent, nonzero, if_false] using ctxT.pc
    have idxS : u.readReg64 .x21 = BitVec.ofNat 64 i.val := ctxS.index nonzero
    have idxT : v.readReg64 .x21 = BitVec.ofNat 64 i.val := by
      change v.readReg64 .x21 = BitVec.ofNat 64 (rounds c.exponentWords.value 96 - 1)
      rw [exponent]; exact ctxT.index (exponent ▸ nonzero)
    have ds : u.readReg64 .x22 = BitVec.ofNat 64 chosen.val := ctxS.digit nonzero
    have dt : v.readReg64 .x22 = BitVec.ofNat 64 chosen.val := by
      change v.readReg64 .x22 = BitVec.ofNat 64 (digit c.exponentWords.value (rounds c.exponentWords.value 96 - 1))
      rw [exponent]; exact ctxT.digit (exponent ▸ nonzero)
    obtain ⟨p, q, middle, middleCount, three, four, first, second⟩ := first_digit_paired i chosen ctxS.work ctxT.work
      ctxS.live ctxT.live atS atT ds dt idxS idxT ctxS.destination ctxT.destination ctxS.address ctxT.address
      a b ctxS.table ctxT.table wcS wcT mcS mcT stack
    have extent : below ≤ 96 := by omega
    obtain ⟨outS, outT, late, lateCount, five, six, endS, endT⟩ := rounds_paired below chosen.val extent first second
      (three.keeps_code wcS) (four.keeps_code wcT) (three.keeps_code mcS) (four.keeps_code mcT) stack address exponent
    have folded := fold_initial_digit c.exponentWords.value nonzero (exponent_value_fits c.exponentWords)
    rw [folded] at endS endT
    rw [exponent] at endT
    refine ⟨outS, outT, (early ++ middle) ++ late, ?_, (one.append three).append five, (two.append four).append six, endS, endT⟩
    rw [List.length_append, List.length_append, middleCount]
    omega
  · have zero : rounds c.exponentWords.value 96 = 0 := Classical.not_not.mp nonzero
    have atS : u.pc = base + 184#64 := by simpa only [zero, if_true] using ctxS.pc
    have atT : v.pc = base + 184#64 := by simpa only [← exponent, zero, if_true] using ctxT.pc
    obtain ⟨outS, outT, late, lateCount, three, four, endS, endT⟩ := zero_paired ctxS.work ctxT.work ctxS.live ctxT.live
      atS atT ctxS.destination ctxT.destination ctxS.address ctxT.address (fun j _ => ctxS.table j) (fun j _ => ctxT.table j)
      wcS wcT mcS mcT stack
    have exactZero := scanned_digits c.exponentWords.value (exponent_value_fits c.exponentWords)
    rw [zero] at exactZero
    have eZero : c.exponentWords.value = 0 := exactZero.symm
    rw [eZero, ← exponent, eZero]
    refine ⟨outS, outT, early ++ late, ?_, one.append three, two.append four, endS, endT⟩
    rw [List.length_append, lateCount]
    omega

end Crypto.BlsFpPow.ARM64.Standard
