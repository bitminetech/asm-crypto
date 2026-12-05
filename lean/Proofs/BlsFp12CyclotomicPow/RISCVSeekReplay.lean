import Proofs.BlsFp12CyclotomicPow.RISCVControl
import Proofs.BlsFp12CyclotomicPow.RISCVRoundCall

set_option autoImplicit false
set_option maxRecDepth 18000

namespace Crypto.BlsFp12CyclotomicPow.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg Instruction Branch reg_zero reg_put reg_advance)
open Crypto.Baseline

def seekProbe : List Op := [shiftWord, seekBranch]
def seekBack : List Op := [decrement, seekJump]

theorem seek_checks :
    checkFragment 0x96 seekArgs = true ∧ checkFragment 0x9a seekProbe = true ∧
      checkFragment 0xa2 seekBack = true ∧ checkFragment 0xa6 [decrement, topExit] = true := by decide +kernel

theorem seek_probe (s : CPU) (i : Fin 64) (count : s.reg 20#5 = BitVec.ofNat 64 i.val) :
    let t := (s.advance 4).put 5#5 (s.reg 19#5 >>> i.val)
    execute seekProbe s =
      if s.reg 19#5 >>> i.val = 0#64 then t.advance 4 else {t with pc := t.pc + 8#64} := by
  change seekBranch.step (shiftWord.step s) = _
  rw [shift_effect s i count]
  let t := (s.advance 4).put 5#5 (s.reg 19#5 >>> i.val)
  have r : t.reg 5 = s.reg 19#5 >>> i.val := by simp (config := {decide := true}) [t, reg_put, reg_advance]
  have z : t.reg 0 = 0#64 := reg_zero _
  simp only [seekBranch, scalar_step, Instruction.step, Branch.taken, r, z]
  cases h : s.reg 19#5 >>> i.val == 0#64 <;> simp_all

theorem seek_back (s : CPU) :
    execute seekBack s = {(s.put 20#5 (s.reg 20#5 + (-1#64))) with pc := s.pc - 8#64} := by
  simp only [seekBack, execute, List.foldl_cons, List.foldl_nil, decrement, seekJump, scalar_step, Instruction.step]
  simp [CPU.advance, CPU.put]
  bv_omega

def probeEvents (base : Addr) : List (List Access) :=
  [[Access.fetch (base + 0x9a#64) 4], [Access.fetch (base + 0x9e#64) 4]]

def backEvents (base : Addr) : List (List Access) :=
  [[Access.fetch (base + 0xa2#64) 2], [Access.fetch (base + 0xa4#64) 2]]

def seekEvents (base : Addr) (top : Nat) : Nat → List (List Access)
  | 0 => probeEvents base
  | n + 1 =>
    if top ≤ n then probeEvents base ++ (backEvents base ++ seekEvents base top n)
    else probeEvents base

theorem probe_observations (s : CPU) (base : Addr) (pc : s.pc = base + 0x9a#64) :
    observations seekProbe s = probeEvents base := by
  change [[Access.fetch s.pc 4], [Access.fetch (s.pc + 4#64) 4]] = _
  rw [pc, BitVec.add_assoc]
  rfl

theorem back_observations (s : CPU) (base : Addr) (pc : s.pc = base + 0xa2#64) :
    observations seekBack s = backEvents base := by
  change [[Access.fetch s.pc 2], [Access.fetch (s.pc + 2#64) 2]] = _
  rw [pc, BitVec.add_assoc]
  rfl

theorem seek_from_linked {base : Addr} (c : Invocation base) (s : CPU) (ready : Running c.cpu s)
    (pc : s.pc = c.cpu.pc + 0x9a#64) (n : Nat) (fits : n < 64) (count : s.reg 20#5 = BitVec.ofNat 64 n)
    (above : topBit (exponent c.cpu) ≤ n) (nonzero : exponent c.cpu ≠ 0#64) :
    ∃ out, Path c.cpu s (seekEvents c.cpu.pc (topBit (exponent c.cpu)) n) out ∧ Running c.cpu out ∧ out.mem = s.mem ∧
      out.pc = c.cpu.pc + 0xa6#64 ∧ out.reg 20#5 = BitVec.ofNat 64 (topBit (exponent c.cpu)) := by
  induction n generalizing s with
  | zero =>
    let i : Fin 64 := ⟨0, fits⟩
    let out := execute seekProbe s
    have hit : s.reg 19#5 >>> i.val ≠ 0#64 := by simpa [i, ready.pointers.exponent] using nonzero
    have effect : out = {((s.advance 4).put 5#5 (s.reg 19#5 >>> i.val)) with
        pc := (((s.advance 4).put 5#5 (s.reg 19#5 >>> i.val))).pc + 8#64} := by
      unfold out
      rw [seek_probe s i count, if_neg hit]
    have replay := fragment_observations seek_checks.2.1 pc (ready.context.placed c) ⟨rfl, rfl, trivial⟩
    rw [probe_observations s c.cpu.pc pc] at replay
    have mem : out.mem = s.mem := by rw [effect]; rfl
    have reg (r : Reg) (ne : r ≠ 5#5) : out.reg r = s.reg r := by
      rw [effect]
      change ((s.advance 4).put 5#5 _).reg r = _
      by_cases zr : r = 0#5 <;> simp [reg_put, reg_advance, ne, zr, reg_zero] <;> exact (reg_zero _).symm
    have ptr : Pointers c.cpu out :=
      ⟨(reg _ (by decide)).trans ready.pointers.dst, (reg _ (by decide)).trans ready.pointers.src,
        (reg _ (by decide)).trans ready.pointers.exponent, (reg _ (by decide)).trans ready.pointers.sp⟩
    refine ⟨out, replay, ⟨ready.context.of_mem_eq mem, ptr⟩, mem, ?_, ?_⟩
    · rw [effect]
      change s.pc + 4#64 + 8#64 = _
      rw [pc, BitVec.add_assoc, BitVec.add_assoc]
      rfl
    · rw [reg _ (by decide), count, show topBit (exponent c.cpu) = 0 by omega]
  | succ n ih =>
    let i : Fin 64 := ⟨n + 1, fits⟩
    let tested := execute seekProbe s
    have testedRun := fragment_observations seek_checks.2.1 pc (ready.context.placed c) ⟨rfl, rfl, trivial⟩
    rw [probe_observations s c.cpu.pc pc] at testedRun
    have effect := seek_probe s i count
    let t := (s.advance 4).put 5#5 (s.reg 19#5 >>> i.val)
    have unchanged (r : Reg) (ne : r ≠ 5#5) : tested.reg r = s.reg r := by
      change (execute seekProbe s).reg r = _
      rw [effect]
      split <;>
        change t.reg r = s.reg r <;>
        by_cases zr : r = 0#5 <;> simp [t, reg_put, reg_advance, ne, zr, reg_zero] <;> exact (reg_zero _).symm
    have memory : tested.mem = s.mem := by
      change (execute seekProbe s).mem = _
      rw [effect]
      split <;> rfl
    have ptr : Pointers c.cpu tested :=
      ⟨(unchanged _ (by decide)).trans ready.pointers.dst, (unchanged _ (by decide)).trans ready.pointers.src,
        (unchanged _ (by decide)).trans ready.pointers.exponent, (unchanged _ (by decide)).trans ready.pointers.sp⟩
    have ctx : Running c.cpu tested := ⟨ready.context.of_mem_eq memory, ptr⟩
    by_cases zero : s.reg 19#5 >>> i.val = 0#64
    · have afterPC : tested.pc = c.cpu.pc + 0xa2#64 := by
        change (execute seekProbe s).pc = _
        rw [effect, if_pos zero]
        change s.pc + 4#64 + 4#64 = _
        rw [pc, BitVec.add_assoc, BitVec.add_assoc]
        rfl
      have back := fragment_observations seek_checks.2.2.1 afterPC (ctx.context.placed c) ⟨rfl, rfl, trivial⟩
      rw [back_observations tested c.cpu.pc afterPC] at back
      let next := execute seekBack tested
      have ret := seek_back tested
      have kept (r : Reg) (ne : r ≠ 20#5) : next.reg r = tested.reg r := by
        change (execute seekBack tested).reg r = _
        rw [ret]
        change (tested.put 20#5 _).reg r = _
        by_cases zr : r = 0#5 <;> simp [reg_put, ne, zr, reg_zero] <;> exact (reg_zero _).symm
      have nextMem : next.mem = tested.mem := by change (execute seekBack tested).mem = _; rw [ret]; rfl
      have nextPC : next.pc = c.cpu.pc + 0x9a#64 := by
        change (execute seekBack tested).pc = _
        rw [ret]
        change tested.pc - 8#64 = _
        rw [afterPC]
        bv_omega
      have nextCount : next.reg 20#5 = BitVec.ofNat 64 n := by
        change (execute seekBack tested).reg 20#5 = _
        rw [ret]
        change (tested.put 20#5 _).reg 20#5 = _
        rw [reg_put]
        simp only [show (20#5 : Reg) ≠ 0 from by decide, if_false, if_true]
        rw [unchanged 20#5 (by decide), count, BitVec.ofNat_add]
        bv_omega
      have below : topBit (exponent c.cpu) ≤ n := by
        by_contra! h
        have hit : n + 1 = topBit (exponent c.cpu) := by omega
        rw [ready.pointers.exponent, show i.val = n + 1 from rfl, hit] at zero
        have natZero := congrArg BitVec.toNat zero
        rw [shifted_nat, prefix_top _ nonzero] at natZero
        change 1 = 0 at natZero
        omega
      have nextState : Running c.cpu next := ⟨ctx.context.of_mem_eq nextMem,
        ⟨(kept _ (by decide)).trans ptr.dst, (kept _ (by decide)).trans ptr.src,
          (kept _ (by decide)).trans ptr.exponent, (kept _ (by decide)).trans ptr.sp⟩⟩
      obtain ⟨out, path, final, finalMem, finalPC, finalCount⟩ :=
        ih next nextState nextPC (by omega) nextCount below
      exact ⟨out, by simpa only [seekEvents, if_pos below] using testedRun.append (back.append path), final, (finalMem.trans nextMem).trans memory, finalPC, finalCount⟩
    · have found : n + 1 = topBit (exponent c.cpu) := by
        by_contra wrong
        apply zero
        rw [ready.pointers.exponent]
        apply BitVec.eq_of_toNat_eq
        rw [shifted_nat]
        exact prefix_above_top _ nonzero (by change n + 1 > _; omega)
      refine ⟨tested, by simpa only [seekEvents, if_neg (by omega : ¬topBit (exponent c.cpu) ≤ n)] using testedRun, ctx, memory, ?_, ?_⟩
      · change (execute seekProbe s).pc = _
        rw [effect, if_neg zero]
        change s.pc + 4#64 + 8#64 = _
        rw [pc, BitVec.add_assoc, BitVec.add_assoc]
        rfl
      · rw [unchanged _ (by decide), count, found]

end Crypto.BlsFp12CyclotomicPow.RISCV64
