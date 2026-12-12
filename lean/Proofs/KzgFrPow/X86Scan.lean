import Proofs.KzgFrPow.X86ControlFrame

set_option autoImplicit false

namespace Crypto.Kzg.FrPow.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.Poly1305.X86_64 (CodeAuthority loaded)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul.X86_64 (DataPermitted)

def skipRounds : Instr := ⟨.jmp (.rel 0x5a#64), 2⟩

def enteredTest (s : Cpu) := readExponent .scan s
def resumedScan (s : Cpu) := latchState .scan (enteredTest s)
def exitedScan (s : Cpu) := step skipRounds (resumedScan s)

def scanned (e : ExponentWords) : Nat → Cpu → Cpu
  | 0, s => s
  | n + 1, s =>
    if e.value.testBit n then enteredTest s
    else if n = 0 then exitedScan s else scanned e n (resumedScan s)

def scanEvents (e : ExponentWords) : Nat → Cpu → List Event
  | 0, _ => []
  | n + 1, s =>
    let test := powEvents TestKind.scan.code s
    if e.value.testBit n then test
    else
      let more := test ++ powEvents TestKind.scan.latch (enteredTest s)
      if n = 0 then more ++ powEvents [skipRounds] (resumedScan s)
      else more ++ scanEvents e n (resumedScan s)

structure ScanFrame (s t : Cpu) : Prop where
  memory : t.mem = s.mem
  stack : t.regs.get .rsp = s.regs.get .rsp
  exp : t.regs.get .rbp = s.regs.get .rbp
  output : t.regs.get .rbx = s.regs.get .rbx

theorem ScanFrame.trans {a b c : Cpu} (left : ScanFrame a b) (right : ScanFrame b c) : ScanFrame a c :=
  ⟨right.memory.trans left.memory, right.stack.trans left.stack, right.exp.trans left.exp, right.output.trans left.output⟩

structure ScanResources (base : Val) (auth : Authority) (s : Cpu) (e : ExponentWords) : Prop where
  live : s.ms = none
  code : loaded Wrapper.power.bytes base s
  powerExec : CodeAuthority Wrapper.power.bytes base auth
  exponent : ExponentLoaded s e
  exp_grant : ∀ i : Fin 256, DataPermitted auth ⟨false, tableAddress s i.val, 8⟩

theorem ScanResources.branch_target {base : Val} {auth : Authority} {s : Cpu} {e : ExponentWords}
    (r : ScanResources base auth s e) (off : Nat) (fits : off < byteLength Wrapper.power.bytes) :
    canonical (base + BitVec.ofNat 64 off) = true := (r.powerExec.code off fits).1

theorem ScanResources.after_control {base : Val} {auth : Authority} {s t : Cpu} {e : ExponentWords}
    (r : ScanResources base auth s e) (live : t.ms = none) (mem : t.mem = s.mem)
    (_stack : t.regs.get .rsp = s.regs.get .rsp) (exp : t.regs.get .rbp = s.regs.get .rbp) :
    ScanResources base auth t e := by
  refine ⟨live, ?_, r.powerExec, ?_, ?_⟩
  · intro j hj
    simpa only [mem] using r.code j hj
  · intro i
    simpa only [mem, exp] using r.exponent i
  · intro i
    simpa only [tableAddress, exp] using r.exp_grant i

structure ScannedStep (base : Val) (auth : Authority) (e : ExponentWords) (s t : Cpu) (i : Fin 256) : Prop where
  trace : LinkedReplay base auth s (powEvents TestKind.scan.code s) t
  resources : ScanResources base auth t e
  frame : ScanFrame s t
  pc : t.rip = base + (if e.value.testBit i.val then 0xa1#64 else 0x99#64)
  count : t.regs.get .r12 = BitVec.ofNat 64 i.val

theorem scan_test {base : Val} {auth : Authority} {e : ExponentWords} {s : Cpu} (r : ScanResources base auth s e)
    (pc : s.rip = base + 0x83#64) (i : Fin 256)
    (count : s.regs.get .r12 = BitVec.ofNat 64 i.val) : ScannedStep base auth e s (enteredTest s) i := by
  have can : canonical (s.rip + (22#64 + TestKind.scan.displacement)) = true := by
    rw [pc, BitVec.add_assoc]
    exact r.branch_target 0xa1 (by decide +kernel)
  obtain ⟨after, live, mem, idx, exp⟩ := read_exponent_effect .scan s i r.live count r.exponent can
  have stack := read_exponent_keeps .scan s .rsp (by decide) (by decide) r.live i count can
  have output := read_exponent_keeps .scan s .rbx (by decide) (by decide) r.live i count can
  refine ⟨TestKind.scan.replay pc r.code r.powerExec i r.live count (r.exp_grant i) r.exponent can,
    r.after_control live mem stack exp, ⟨mem, stack, exp, output⟩, ?_, idx.trans count⟩
  change (enteredTest s).rip = _ at after
  rw [after, pc]
  cases e.value.testBit i.val <;> simp only [TestKind.taken, Bool.false_eq_true, if_false, if_true, BitVec.add_assoc] <;> rfl

structure ScanLatch (base : Val) (auth : Authority) (e : ExponentWords) (s t : Cpu) (i : Fin 256) : Prop where
  trace : LinkedReplay base auth s (powEvents TestKind.scan.latch s) t
  resources : ScanResources base auth t e
  frame : ScanFrame s t
  pc : t.rip = base + (if i.val = 0 then 0x9f#64 else 0x83#64)
  count : 0 < i.val → t.regs.get .r12 = BitVec.ofNat 64 (i.val - 1)

theorem scan_latch {base : Val} {auth : Authority} {e : ExponentWords} {s : Cpu} (r : ScanResources base auth s e)
    (pc : s.rip = base + 0x99#64) (i : Fin 256)
    (count : s.regs.get .r12 = BitVec.ofNat 64 i.val) : ScanLatch base auth e s (latchState .scan s) i := by
  have can : canonical (s.rip + (6#64 + TestKind.scan.latchDisplacement)) = true := by
    rw [pc, BitVec.add_assoc]
    exact r.branch_target 0x83 (by decide +kernel)
  obtain ⟨pos, index, mem, live⟩ := latch_effect s i TestKind.scan.latchDisplacement r.live count can
  have stay (reg : GPR) (other : GPR.r12 ≠ reg) : (latchState .scan s).regs.get reg = s.regs.get reg :=
    latch_keeps .scan s reg other r.live can
  have exp := stay .rbp (by decide)
  have stack := stay .rsp (by decide)
  refine ⟨TestKind.scan.latch_replay pc r.code r.powerExec live, r.after_control live mem stack exp,
    ⟨mem, stack, exp, stay .rbx (by decide)⟩, ?_, ?_⟩
  · change (latchState .scan s).rip = _ at pos
    rw [pos, pc]
    by_cases zero : i.val = 0
    · rw [if_neg (by omega : ¬0 < i.val), if_pos zero, BitVec.add_assoc]; rfl
    · rw [if_pos (by omega : 0 < i.val), if_neg zero, BitVec.add_assoc]; rfl
  · intro positive
    change (latchState .scan s).regs.get .r12 = _ at index
    rw [index, count]
    have parts : (i.val - 1) + 1 = i.val := by omega
    conv_lhs => rw [← parts]
    rw [BitVec.ofNat_add, BitVec.add_sub_cancel]

set_option maxRecDepth 8192 in
theorem zero_jump {base : Val} {auth : Authority} {e : ExponentWords} {s : Cpu} (r : ScanResources base auth s e)
    (pc : s.rip = base + 0x9f#64) :
    LinkedReplay base auth s (powEvents [skipRounds] s) (step skipRounds s) ∧
      ScanResources base auth (step skipRounds s) e ∧ ScanFrame s (step skipRounds s) ∧
      (step skipRounds s).rip = base + 0xfb#64 := by
  have target : s.rip + 2#64 + 0x5a#64 = base + 0xfb#64 := by
    rw [pc, BitVec.add_assoc, BitVec.add_assoc]; rfl
  have visited : canonical (s.rip + 2#64 + 0x5a#64) = true := target.symm ▸ r.branch_target 0xfb (by decide +kernel)
  have effect : step skipRounds s = {s with rip := base + 0xfb#64} := by
    rw [skipRounds, step_jmp_rel _ r.live visited, target]
  have live : (step skipRounds s).ms = none := by rw [effect]; exact r.live
  have frame : ScanFrame s (step skipRounds s) := by rw [effect]; exact ⟨rfl, rfl, rfl, rfl⟩
  have decoded : Wrapper.power.checkFragment 0x9f [skipRounds] = true := by decide +kernel
  have data : PowGrants auth [skipRounds] s := ⟨⟨[], rfl, by simp⟩, trivial⟩
  have trace : LinkedReplay base auth s (powEvents [skipRounds] s) (step skipRounds s) :=
    fragment_replay decoded pc r.code r.powerExec data live
  have resources : ScanResources base auth (step skipRounds s) e :=
    ScanResources.after_control (t := step skipRounds s) r live frame.memory frame.stack frame.exp
  have position : (step skipRounds s).rip = base + 0xfb#64 := by
    rw [effect]
  exact ⟨trace, resources, frame, position⟩

structure SearchResult (base : Val) (auth : Authority) (e : ExponentWords) (s t : Cpu) (n : Nat) : Prop where
  trace : LinkedReplay base auth s (scanEvents e n s) t
  resources : ScanResources base auth t e
  frame : ScanFrame s t
  pc : t.rip = base + (if rounds e.value n = 0 then 0xfb#64 else 0xa1#64)
  count : 0 < rounds e.value n → t.regs.get .r12 = BitVec.ofNat 64 (rounds e.value n - 1)

set_option maxRecDepth 8192 in
theorem scan_for {base : Val} {auth : Authority} {e : ExponentWords} {s : Cpu} (r : ScanResources base auth s e)
    (pc : s.rip = base + 0x83#64) (n : Nat) (fits : n < 256)
    (count : s.regs.get .r12 = BitVec.ofNat 64 n) :
    SearchResult base auth e s (scanned e (n + 1) s) (n + 1) := by
  induction n generalizing s with
  | zero =>
    let i : Fin 256 := ⟨0, by decide⟩
    have first := scan_test r pc i count
    cases bit : e.value.testBit 0
    · have skip : e.value.testBit 0 ≠ true := by simp [bit]
      have atLatch : (enteredTest s).rip = base + 0x99#64 := by
        have p : (enteredTest s).rip = base + (if e.value.testBit 0 then 0xa1#64 else 0x99#64) := first.pc
        rwa [if_neg skip] at p
      have next := scan_latch first.resources atLatch i first.count
      have atJump : (resumedScan s).rip = base + 0x9f#64 := next.pc
      obtain ⟨jump, resources, frame, ret⟩ := zero_jump next.resources atJump
      have after : scanned e (0 + 1) s = exitedScan s := by rw [scanned, if_neg skip, if_pos rfl]
      have number : rounds e.value (0 + 1) = 0 := by rw [rounds, if_neg skip]; rfl
      rw [after]
      refine ⟨?_, resources, (first.frame.trans next.frame).trans frame, ?_, ?_⟩
      · rw [scanEvents, if_neg skip, if_pos rfl]
        exact (first.trace.append next.trace).append jump
      · rw [number, if_pos rfl]; exact ret
      · rw [number]; omega
    · have after : scanned e (0 + 1) s = enteredTest s := by rw [scanned, if_pos bit]
      have number : rounds e.value (0 + 1) = 1 := by rw [rounds, if_pos bit]
      rw [after]
      refine ⟨?_, first.resources, first.frame, ?_, ?_⟩
      · rw [scanEvents, if_pos bit]; exact first.trace
      · rw [number, if_neg (by decide : (1 : Nat) ≠ 0)]
        have p : (enteredTest s).rip = base + (if e.value.testBit 0 then 0xa1#64 else 0x99#64) := first.pc
        simpa only [if_pos bit] using p
      · rw [number]; exact fun _ => first.count
  | succ n ih =>
    let i : Fin 256 := ⟨n + 1, fits⟩
    have first := scan_test r pc i count
    cases bit : e.value.testBit (n + 1)
    · have skip : e.value.testBit (n + 1) ≠ true := by simp [bit]
      have atLatch : (enteredTest s).rip = base + 0x99#64 := by
        have p : (enteredTest s).rip = base + (if e.value.testBit (n + 1) then 0xa1#64 else 0x99#64) := first.pc
        simpa only [if_neg skip] using p
      have next := scan_latch first.resources atLatch i first.count
      have more : n + 1 ≠ 0 := by omega
      have again : (resumedScan s).rip = base + 0x83#64 := by simpa only [i, if_neg more] using next.pc
      have idx : (resumedScan s).regs.get .r12 = BitVec.ofNat 64 n := next.count (by show 0 < n + 1; omega)
      have rest := ih next.resources again (by omega) idx
      have after : scanned e (n + 1 + 1) s = scanned e (n + 1) (resumedScan s) := by rw [scanned, if_neg skip, if_neg more]
      have number : rounds e.value (n + 1 + 1) = rounds e.value (n + 1) := by rw [rounds, if_neg skip]
      rw [after]
      refine ⟨?_, rest.resources, (first.frame.trans next.frame).trans rest.frame, ?_, ?_⟩
      · rw [scanEvents, if_neg skip, if_neg more]
        exact (first.trace.append next.trace).append rest.trace
      · rw [number]; exact rest.pc
      · rw [number]; exact rest.count
    · have after : scanned e (n + 1 + 1) s = enteredTest s := by rw [scanned, if_pos bit]
      have number : rounds e.value (n + 1 + 1) = n + 1 + 1 := by rw [rounds, if_pos bit]
      rw [after]
      refine ⟨?_, first.resources, first.frame, ?_, ?_⟩
      · rw [scanEvents, if_pos bit]; exact first.trace
      · rw [number, if_neg (by omega : n + 1 + 1 ≠ 0)]
        have p : (enteredTest s).rip = base + (if e.value.testBit (n + 1) then 0xa1#64 else 0x99#64) := first.pc
        simpa only [if_pos bit] using p
      · rw [number]; exact fun _ => first.count

end Crypto.Kzg.FrPow.X86_64
