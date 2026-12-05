import Proofs.KzgFrInverse.X86Scan
import Proofs.KzgFrInverse.X86Fragments

namespace Crypto.Kzg.FrInverse.X86_64

open X86 Crypto.Baseline
open Crypto.Kzg.FrPow (ExponentWords)
open Crypto.Poly1305.X86_64 (CodeAuthority DataGrants loaded localAccesses execute_append move move_effect)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X25519.Mul.X86_64 (publicEvents)
open Crypto.X25519.Invert.X86_64 (shiftByCL testLowBit decrement decrement_effect)
open Crypto.Kzg.FrMul.X86_64 (DataPermitted)

def TestKind.offset : TestKind → Nat
  | .scan => 0x83
  | .round => 0xb2

def TestKind.latchOffset : TestKind → Nat
  | .scan => 0x99
  | .round => 0xda

def TestKind.latchDisplacement : TestKind → Val
  | .scan => -28#64
  | .round => -63#64

def TestKind.code (kind : TestKind) : List Instr :=
  exponentPrefix ++ [shiftByCL, testLowBit, ⟨.jcc kind.condition kind.displacement, 2⟩]

def TestKind.latch (kind : TestKind) : List Instr := [decrement, ⟨.jcc .ns kind.latchDisplacement, 2⟩]

def latchState (kind : TestKind) (s : Cpu) :=
  step ⟨.jcc .ns kind.latchDisplacement, 2⟩ (step decrement s)

theorem TestKind.checked (kind : TestKind) :
    Wrapper.power.checkFragment kind.offset kind.code = true ∧
    Wrapper.power.checkFragment kind.latchOffset kind.latch = true := by
  cases kind <;> decide +kernel

private theorem empty_data {a : Authority} (s : Cpu) (i : Instr) (known : localAccesses s i = some []) :
    ∃ data, localAccesses s i = some data ∧ ∀ d ∈ data, DataPermitted a d :=
  ⟨[], known, by simp⟩

theorem table_grant_addr {s : Cpu} (index : Fin 256) (alive : s.ms = none)
    (count : s.regs.get .r12 = BitVec.ofNat 64 index.val) :
    let ready := step selectLimb (step (move .rcx .r12) s)
    tableOperand.addr ready (ready.rip + 5#64) = tableAddress s index.val := by
  let u := step (move .rcx .r12) s
  let v := step selectLimb u
  have initial := move_effect s .rcx .r12 alive
  have live : u.ms = none := (congrArg Cpu.ms initial).trans alive
  obtain ⟨word, _, _, base, _, _⟩ := select_limb_effect u live
  have setIndex : u.regs.get .rcx = BitVec.ofNat 64 index.val := by
    change (step (move .rcx .r12) s).regs.get .rcx = _
    rw [initial, Regs.get_set_same, count]
  have pointer : u.regs.get .rbp = s.regs.get .rbp := by
    change (step (move .rcx .r12) s).regs.get .rbp = _
    rw [initial, Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ .rbp)]
  have scaled : (BitVec.ofNat 64 index.val >>> 6) * 8#64 = BitVec.ofNat 64 (8 * (index.val / 64)) := by
    apply BitVec.eq_of_toNat_eq
    have fits : index.val < 2 ^ 64 := by have := index.isLt; omega
    rw [BitVec.toNat_mul, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits,
      Nat.shiftRight_eq_div_pow]
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    rw [Nat.mul_comm (index.val / 64)]
  change tableOperand.addr v (v.rip + 5#64) = _
  simp only [tableOperand, Ea.addr, Ea.offset, Scale.toVal, Option.isSome_some, Option.isSome_none,
    Bool.true_and, Bool.false_and, Bool.false_eq_true, if_false, BitVec.add_zero]
  rw [base, pointer, word, setIndex]
  change s.regs.get .rbp + (BitVec.ofNat 64 index.val >>> 6) * 8#64 + 0#64 = _
  rw [scaled, BitVec.add_zero]
  rfl

theorem TestKind.grants (kind : TestKind) {a : Authority} {s : Cpu}
    (index : Fin 256) (alive : s.ms = none) (count : s.regs.get .r12 = BitVec.ofNat 64 index.val)
    (read : DataPermitted a ⟨false, tableAddress s index.val, 8⟩) :
    DataGrants a kind.code s := by
  let u := step selectLimb (step (move .rcx .r12) s)
  have access : tableOperand.addr u (u.rip + 5#64) = tableAddress s index.val := table_grant_addr index alive count
  have load : ∃ data, localAccesses u tableLoad = some data ∧ ∀ d ∈ data, DataPermitted a d := by
    refine ⟨[⟨false, tableAddress s index.val, 8⟩], ?_, ?_⟩
    · change some [(⟨false, tableOperand.addr u (u.rip + 5#64), 8⟩ : Crypto.ARM64.Imported.DataAccess)] = _
      rw [access]
    · intro d mem
      exact List.mem_singleton.mp mem ▸ read
  cases kind <;> exact ⟨empty_data _ _ rfl, empty_data _ _ rfl, load,
    empty_data _ _ rfl, empty_data _ _ rfl, empty_data _ _ rfl, empty_data _ _ rfl, trivial⟩

theorem TestKind.replay (kind : TestKind) {e : ExponentWords} {base : Val} {a : Authority} {s : Cpu}
    (pc : s.rip = powerBase base + BitVec.ofNat 64 kind.offset)
    (code : loaded Wrapper.power.bytes (Wrapper.power.address base) s)
    (exec : CodeAuthority Wrapper.power.bytes (Wrapper.power.address base) a)
    (index : Fin 256) (alive : s.ms = none) (count : s.regs.get .r12 = BitVec.ofNat 64 index.val)
    (mayRead : DataPermitted a ⟨false, tableAddress s index.val, 8⟩)
    (literal : ExponentLoaded s e) (target : canonical (s.rip + (22#64 + kind.displacement)) = true) :
    LinkedReplay base a s (publicEvents kind.code s) (readExponent kind s) := by
  have safe := (read_exponent_effect kind s index alive count literal target).2.1
  have effect : execute kind.code s = readExponent kind s := by rw [TestKind.code, execute_append]; rfl
  have live : (execute kind.code s).ms = none := by rw [effect]; exact safe
  have path := fragment_replay kind.checked.1 pc code exec (kind.grants index alive count mayRead) live
  rwa [effect] at path

theorem TestKind.latch_replay (kind : TestKind) {base : Val} {a : Authority} {s : Cpu}
    (pc : s.rip = powerBase base + BitVec.ofNat 64 kind.latchOffset)
    (code : loaded Wrapper.power.bytes (Wrapper.power.address base) s)
    (exec : CodeAuthority Wrapper.power.bytes (Wrapper.power.address base) a)
    (live : (latchState kind s).ms = none) :
    LinkedReplay base a s (publicEvents kind.latch s) (latchState kind s) := by
  have grants : DataGrants a kind.latch s := ⟨empty_data _ _ rfl, empty_data _ _ rfl, trivial⟩
  exact fragment_replay kind.checked.2 pc code exec grants live

end Crypto.Kzg.FrInverse.X86_64
