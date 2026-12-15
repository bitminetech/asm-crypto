import Proofs.P256ECDH.X86EntryReplay

namespace Crypto.P256.ECDH.X86_64

open Crypto.P256.PublicKey (order valid orderWords orderWords_value limbOr limbOr_zero accept_limbs)

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Poly1305.X86_64 (localAccesses readWord execute_append)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.P256.PointLoad.X86_64 (permits_read copyInput copy_input)
open Crypto.P256.PointMul.X86_64 (restoreCode)

set_option maxRecDepth 23000
set_option maxHeartbeats 3500000

private theorem addressless (a : Authority) (s : Cpu) :
    DataGrants a prepareGate s ∧ DataGrants a branchGate s := by
  constructor
  · exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩,
      ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
  · exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩,
      ⟨[], rfl, by simp⟩, trivial⟩

private theorem word_read {base : Val} {a : Authority} {s t : Cpu} [Prefix s] (c : Entry base a s)
    (arrived : t.regs.get .rdx = (constants base).base + 104#64)
    (live : t.ms = none) (carried : Bool) (r : GPR) (off : Nat) (fits : off + 8 ≤ 32) :
    DataGrants a (compareWord carried r (BitVec.ofNat 64 off)) t := by
  have move : step ⟨.mov .q (.reg .rax) (.reg r), 3⟩ t = copyInput t r := copy_input t r live
  have read : observes (copyInput t r)
      ⟨.bin (if carried then .sbb else .sub) .q (.reg .rax) (.mem (fromReg .rdx (BitVec.ofNat 64 off))),
        if carried then 4 else 3⟩ = some [readWord (t.regs.get .rdx + BitVec.ofNat 64 off)] := by
    cases carried <;> simp [observes, copyInput, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, fromReg, Ea.addr, Ea.offset, Regs.get_set_ne, readWord]
  simp only [compareWord, DataGrants, move]
  refine ⟨⟨[], rfl, by simp⟩, ⟨_, read, ?_⟩, trivial⟩
  intro acc here
  obtain rfl := List.mem_singleton.mp here
  rw [arrived, BitVec.add_assoc]
  have addr : 104#64 + BitVec.ofNat 64 off = BitVec.ofNat 64 (104 + off) := by
    conv_rhs => rw [BitVec.ofNat_add]
  rw [addr]
  exact permits_read c.tableRead _ 8 (by change 104 + off + 8 ≤ 336; omega)

theorem gate_grants {base : Val} {a : Authority} {s : Cpu} [Prefix s] (c : Entry base a s) :
    DataGrants a gate (entered s) := by
  let start := entered s
  let p := execute prepareGate start
  let a0 := execute (compareWord false .r8 0) p
  let a1 := execute (compareWord true .r9 8) a0
  let a2 := execute (compareWord true .r10 16) a1
  have ent := enter_native c
  have prep : Prepared start p := gate_prepared start ent.live
  have table : p.regs.get .rdx = (constants base).base + 104#64 := by
    rw [prep.table]
    change (entered s).rip + 0x2495#64 = _
    rw [ent.pc]
    simp only [constants, BitVec.add_assoc]
    rfl
  have one : WordComparison false .r8 0 p a0 := word_compare false .r8 0 p prep.live
  have two : WordComparison true .r9 8 a0 a1 := word_compare true .r9 8 a0 one.live
  have three : WordComparison true .r10 16 a1 a2 := word_compare true .r10 16 a1 two.live
  have p0 : a0.regs.get .rdx = (constants base).base + 104#64 := (one.saved _ (by decide)).trans table
  have p1 : a1.regs.get .rdx = (constants base).base + 104#64 := (two.saved _ (by decide)).trans p0
  have p2 : a2.regs.get .rdx = (constants base).base + 104#64 := (three.saved _ (by decide)).trans p1
  have all : DataGrants a compareModulus p := by
    simp only [compareModulus, data_grants_append, execute_append]
    change ((DataGrants a (compareWord false .r8 0) p ∧ DataGrants a (compareWord true .r9 8) a0) ∧
      DataGrants a (compareWord true .r10 16) a1) ∧ DataGrants a (compareWord true .r11 24) a2
    exact ⟨⟨⟨word_read c table prep.live false .r8 0 (by decide), word_read c p0 one.live true .r9 8 (by decide)⟩,
      word_read c p1 two.live true .r10 16 (by decide)⟩, word_read c p2 three.live true .r11 24 (by decide)⟩
  simp only [gate, data_grants_append]
  exact ⟨⟨(addressless _ _).1, all⟩, (addressless _ _).2⟩

theorem gate_replay {base : Val} {a : Authority} {s : Cpu} [Prefix s] (c : Entry base a s) :
    LinkedReplay (family base) a (entered s) (parentTrace gate (entered s)) (tested s) := by
  have verified : checkFragment 75 gate = true := by decide +kernel
  have rights := c.executable .main
  have loaded := (entry_replay c).keeps_code ⟨rights.code, rights.separate⟩ (c.code .main)
  exact fragment_replay verified (enter_native c).pc loaded rights (gate_grants c) (native_gate c).live

theorem rejected_replay {base : Val} {a : Authority} {s : Cpu} [Prefix s] (c : Entry base a s)
    (bad : valid (inputValue s) = false) :
    LinkedReplay (family base) a s
      ((prefixEvents s ++ parentTrace gate (entered s)) ++ parentTrace restoreCode (tested s))
      (rejected s) ∧ Rejected s (rejected s) := by
  have front := (entry_replay c).append (gate_replay c)
  obtain ⟨pc, result⟩ := rejected_returns c bad
  have verified : checkFragment 282 restoreCode = true := by decide +kernel
  have rights := c.executable .main
  have loaded := front.keeps_code ⟨rights.code, rights.separate⟩ (c.code .main)
  have check := native_gate c
  have endPath := fragment_replay verified pc loaded rights (restore_grants c.toInitial check.live
    (check.stack.trans (enter_native c).stack)) result.live
  exact ⟨front.append endPath, result⟩

end Crypto.P256.ECDH.X86_64
