import Proofs.KzgFrPow.RISCVControlPath
import Proofs.KzgFrPow.ExponentWords

set_option autoImplicit false

namespace Crypto.Kzg.FrPow.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg)
open Crypto.Kzg.FrInverse.RISCV64 (latch_effect tableAddress)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.X25519.Invert.RISCV64 (Op scalar observations)

def skipRounds : Op := scalar (.jump 80#64) 2

def tested (s : CPU) := run (readExponent .scan) s
def resumed (s : CPU) := runLatch TestSite.scan.displacement (tested s)
def zeroExit (s : CPU) := skipRounds.step (resumed s)

def scanned (e : ExponentWords) : Nat → CPU → CPU
  | 0, s => s
  | n + 1, s =>
    if e.value.testBit n then tested s
    else if n = 0 then zeroExit s else scanned e n (resumed s)

def scanEvents (e : ExponentWords) : Nat → CPU → List (List Access)
  | 0, _ => []
  | n + 1, s =>
    let test := observations (readExponent .scan) s
    if e.value.testBit n then test
    else
      let more := test ++ observations TestSite.scan.latch (tested s)
      if n = 0 then more ++ observations [skipRounds] (resumed s)
      else more ++ scanEvents e n (resumed s)

structure ScanFrame (s t : CPU) : Prop where
  memory : t.mem = s.mem
  stack : t.reg 2#5 = s.reg 2#5
  exp : t.reg 18#5 = s.reg 18#5
  output : t.reg 9#5 = s.reg 9#5

theorem ScanFrame.trans {s t u : CPU} (a : ScanFrame s t) (b : ScanFrame t u) : ScanFrame s u :=
  ⟨b.memory.trans a.memory, b.stack.trans a.stack, b.exp.trans a.exp, b.output.trans a.output⟩

structure ScanResources (base : Addr) (s : CPU) (e : ExponentWords) : Prop where
  code : LinkedCodeLoaded base s.mem
  powerExec : CodeGrants Routine.power.bytes (Routine.power.address base) s
  exponent : ExponentLoaded s e
  exponent_access : ∀ i : Fin 256, s.mem.canRead (tableAddress s i.val) 8 = true ∧
    (tableAddress s i.val).toNat % 8 = 0

theorem ScanResources.after_control {base : Addr} {s t : CPU} {e : ExponentWords}
    (resources : ScanResources base s e) (memory : t.mem = s.mem)
    (_stack : t.reg 2#5 = s.reg 2#5) (exp : t.reg 18#5 = s.reg 18#5) :
    ScanResources base t e := by
  refine ⟨memory.symm ▸ resources.code, ?_, ?_, ?_⟩
  · exact ⟨resources.powerExec.align, by simpa only [memory] using resources.powerExec.executable⟩
  · intro j
    simpa only [memory, exp] using resources.exponent j
  · intro i
    simpa only [memory, tableAddress, exp] using resources.exponent_access i

structure TestResult (base : Addr) (e : ExponentWords) (s t : CPU) (i : Fin 256) : Prop where
  trace : LinkedReplay base s (observations (readExponent .scan) s) t
  resources : ScanResources base t e
  frame : ScanFrame s t
  pc : t.pc = base + (if e.value.testBit i.val then 0x80#64 else 0x78#64)
  count : t.reg 19#5 = BitVec.ofNat 64 i.val

theorem scan_test {base : Addr} {e : ExponentWords} {s : CPU} (r : ScanResources base s e)
    (pc : s.pc = base + 0x60#64) (i : Fin 256)
    (index : s.reg 19#5 = BitVec.ofNat 64 i.val) : TestResult base e s (tested s) i := by
  have grant := r.exponent_access i
  have path := TestSite.scan.replay pc r.code r.powerExec i index grant.1 grant.2
  have effect := read_exponent_effect .scan s i index r.exponent
  have stack := TestSite.scan.control_keeps s 2#5 (by decide)
  have exp := TestSite.scan.control_keeps s 18#5 (by decide)
  have destination := TestSite.scan.control_keeps s 9#5 (by decide)
  refine ⟨path, r.after_control effect.2.2 stack exp, ⟨effect.2.2, stack, exp, destination⟩, ?_, effect.2.1.trans index⟩
  change (run (readExponent .scan) s).pc = _
  rw [effect.1, pc]
  cases e.value.testBit i.val <;> simp only [TestSite.next, Bool.false_eq_true, if_false, if_true, BitVec.add_assoc] <;> rfl

structure LatchResult (base : Addr) (e : ExponentWords) (s t : CPU) (i : Fin 256) : Prop where
  trace : LinkedReplay base s (observations TestSite.scan.latch s) t
  resources : ScanResources base t e
  frame : ScanFrame s t
  pc : t.pc = base + (if i.val = 0 then 0x7e#64 else 0x60#64)
  count : 0 < i.val → t.reg 19#5 = BitVec.ofNat 64 (i.val - 1)

theorem scan_latch {base : Addr} {e : ExponentWords} {s : CPU} (r : ScanResources base s e)
    (pc : s.pc = base + 0x78#64) (i : Fin 256)
    (index : s.reg 19#5 = BitVec.ofNat 64 i.val) :
    LatchResult base e s (runLatch TestSite.scan.displacement s) i := by
  have path := TestSite.scan.latch_replay pc r.code r.powerExec
  obtain ⟨position, count, memory⟩ := latch_effect s i TestSite.scan.displacement index
  have keep (r : Reg) (different : r ≠ 19#5) : (runLatch TestSite.scan.displacement s).reg r = s.reg r := by
    apply run_keeps_register TestSite.scan.latch
    have slots : TestSite.scan.latch.map Op.registerTarget = [some 19#5, none] := by decide
    have allowed : (TestSite.scan.latch.map Op.registerTarget).all (· != some r) = true := by
      rw [slots]
      simp [Ne.symm different]
    simpa only [List.all_map, Function.comp_def] using allowed
  have stack := keep 2#5 (by decide)
  have exp := keep 18#5 (by decide)
  have output := keep 9#5 (by decide)
  refine ⟨path, r.after_control memory stack exp, ⟨memory, stack, exp, output⟩, ?_, ?_⟩
  · change (runLatch TestSite.scan.displacement s).pc = _ at position
    rw [position, pc]
    by_cases zero : i.val = 0 <;> simp [zero, TestSite.displacement, BitVec.add_assoc, Nat.pos_iff_ne_zero]
  · intro positive
    change (runLatch TestSite.scan.displacement s).reg 19#5 = _ at count
    rw [count, index]
    have partition : (i.val - 1) + 1 = i.val := by omega
    conv_lhs => rw [← partition]
    rw [BitVec.ofNat_add, BitVec.add_sub_cancel]

set_option maxRecDepth 8192 in
theorem zero_jump {base : Addr} {e : ExponentWords} {s : CPU} (r : ScanResources base s e)
    (pc : s.pc = base + 0x7e#64) :
    LinkedReplay base s (observations [skipRounds] s) (skipRounds.step s) ∧
      ScanResources base (skipRounds.step s) e ∧ ScanFrame s (skipRounds.step s) ∧
      (skipRounds.step s).pc = base + 0xce#64 := by
  have decoded : checkFragment .power 0x7e [skipRounds] = true := by decide +kernel
  have effect : skipRounds.step s = {s with pc := s.pc + 80#64} := rfl
  have frame : ScanFrame s (skipRounds.step s) := by rw [effect]; exact ⟨rfl, rfl, rfl, rfl⟩
  have position : (skipRounds.step s).pc = base + 0xce#64 := by
    rw [effect, pc, BitVec.add_assoc]
    rfl
  exact ⟨fragment_replay decoded pc r.code r.powerExec ⟨rfl, trivial⟩,
    r.after_control frame.memory frame.stack frame.exp, frame, position⟩

structure SearchResult (base : Addr) (e : ExponentWords) (s t : CPU) (n : Nat) : Prop where
  trace : LinkedReplay base s (scanEvents e n s) t
  resources : ScanResources base t e
  frame : ScanFrame s t
  pc : t.pc = base + (if rounds e.value n = 0 then 0xce#64 else 0x80#64)
  count : 0 < rounds e.value n → t.reg 19#5 = BitVec.ofNat 64 (rounds e.value n - 1)

set_option maxRecDepth 8192 in
theorem scan_for {base : Addr} {e : ExponentWords} {s : CPU} (r : ScanResources base s e)
    (pc : s.pc = base + 0x60#64) (n : Nat) (fits : n < 256)
    (count : s.reg 19#5 = BitVec.ofNat 64 n) :
    SearchResult base e s (scanned e (n + 1) s) (n + 1) := by
  induction n generalizing s with
  | zero =>
    let i : Fin 256 := ⟨0, by decide⟩
    have first := scan_test r pc i count
    cases bit : e.value.testBit 0
    · have skip : e.value.testBit 0 ≠ true := by simp [bit]
      have atLatch : (tested s).pc = base + 0x78#64 := by
        have p : (tested s).pc = base + (if e.value.testBit 0 then 0x80#64 else 0x78#64) := first.pc
        rwa [if_neg skip] at p
      have next := scan_latch first.resources atLatch i first.count
      have atJump : (resumed s).pc = base + 0x7e#64 := next.pc
      obtain ⟨jump, resources, frame, ret⟩ := zero_jump next.resources atJump
      have after : scanned e (0 + 1) s = zeroExit s := by rw [scanned, if_neg skip, if_pos rfl]
      have number : rounds e.value (0 + 1) = 0 := by rw [rounds, if_neg skip]; rfl
      rw [after]
      refine ⟨?_, resources, (first.frame.trans next.frame).trans frame, ?_, ?_⟩
      · rw [scanEvents, if_neg skip, if_pos rfl]
        exact (first.trace.append next.trace).append jump
      · rw [number, if_pos rfl]; exact ret
      · rw [number]; omega
    · have after : scanned e (0 + 1) s = tested s := by rw [scanned, if_pos bit]
      have number : rounds e.value (0 + 1) = 1 := by rw [rounds, if_pos bit]
      rw [after]
      refine ⟨?_, first.resources, first.frame, ?_, ?_⟩
      · rw [scanEvents, if_pos bit]; exact first.trace
      · rw [number, if_neg (by decide : (1 : Nat) ≠ 0)]
        have p : (tested s).pc = base + (if e.value.testBit 0 then 0x80#64 else 0x78#64) := first.pc
        simpa only [if_pos bit] using p
      · rw [number]; exact fun _ => first.count
  | succ n ih =>
    let i : Fin 256 := ⟨n + 1, fits⟩
    have first := scan_test r pc i count
    cases bit : e.value.testBit (n + 1)
    · have skip : e.value.testBit (n + 1) ≠ true := by simp [bit]
      have atLatch : (tested s).pc = base + 0x78#64 := by
        have p : (tested s).pc = base + (if e.value.testBit (n + 1) then 0x80#64 else 0x78#64) := first.pc
        simpa only [if_neg skip] using p
      have next := scan_latch first.resources atLatch i first.count
      have more : n + 1 ≠ 0 := by omega
      have again : (resumed s).pc = base + 0x60#64 := by simpa only [i, if_neg more] using next.pc
      have idx : (resumed s).reg 19#5 = BitVec.ofNat 64 n := next.count (by show 0 < n + 1; omega)
      have rest := ih next.resources again (by omega) idx
      have after : scanned e (n + 1 + 1) s = scanned e (n + 1) (resumed s) := by rw [scanned, if_neg skip, if_neg more]
      have number : rounds e.value (n + 1 + 1) = rounds e.value (n + 1) := by rw [rounds, if_neg skip]
      rw [after]
      refine ⟨?_, rest.resources, (first.frame.trans next.frame).trans rest.frame, ?_, ?_⟩
      · rw [scanEvents, if_neg skip, if_neg more]
        exact (first.trace.append next.trace).append rest.trace
      · rw [number]; exact rest.pc
      · rw [number]; exact rest.count
    · have after : scanned e (n + 1 + 1) s = tested s := by rw [scanned, if_pos bit]
      have number : rounds e.value (n + 1 + 1) = n + 1 + 1 := by rw [rounds, if_pos bit]
      rw [after]
      refine ⟨?_, first.resources, first.frame, ?_, ?_⟩
      · rw [scanEvents, if_pos bit]; exact first.trace
      · rw [number, if_neg (by omega : n + 1 + 1 ≠ 0)]
        have p : (tested s).pc = base + (if e.value.testBit (n + 1) then 0x80#64 else 0x78#64) := first.pc
        simpa only [if_pos bit] using p
      · rw [number]; exact fun _ => first.count

end Crypto.Kzg.FrPow.RISCV64
