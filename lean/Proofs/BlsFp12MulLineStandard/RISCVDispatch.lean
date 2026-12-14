import Proofs.BlsFp12MulLineStandard.RISCVContext

namespace Crypto.BlsFp12MulLineStandard.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access reg_put reg_zero)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations runDecoded run_append)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay fragment_replay)

def entered (site : Site) (off : Nat) (s : CPU) : CPU :=
  (call site off).step (runDecoded (arguments site) s)

private theorem call_reg (site : Site) (off : Nat) (s : CPU) (r : Reg) (away : r ≠ 1#5) :
    ((call site off).step s).reg r = s.reg r := by
  rw [call_step]
  change (s.put 1#5 (s.pc + 4#64)).reg r = _
  simp only [reg_put, if_neg away]
  split
  · rename_i h
    rw [h, reg_zero]
  · rfl

private theorem call_link (site : Site) (off : Nat) (s : CPU) :
    ((call site off).step s).reg 1#5 = s.pc + 4#64 := by
  rw [call_step]
  change (s.put 1#5 (s.pc + 4#64)).reg 1#5 = _
  rw [reg_put, if_neg (by decide), if_pos rfl]

private theorem callee_pc {site : Site} {off : Nat} {origin current : CPU}
    (pc : current.pc = origin.pc + BitVec.ofNat 64 off) :
    ((call site off).step current).pc = (anchor origin site.operation.riscvDelta).pc := by
  rw [call_step]
  change current.pc + _ = origin.pc + _
  rw [pc, BitVec.add_assoc, ← BitVec.ofInt_natCast, ← BitVec.ofInt_add]
  congr 2
  omega

def codes (site : Site) (off : Nat) : List Op := arguments site ++ [call site off]

private theorem code_grants (site : Site) (off : Nat) (s : CPU) : DataGrants (codes site off) s := by
  rw [codes, Crypto.AES128CTR.RISCV64.data_grants_append]
  refine ⟨argument_grants site s, ?_⟩
  exact ⟨rfl, trivial⟩

structure Entered (origin child : CPU) (site : Site) (off : Nat) : Prop where
  pc : child.pc = (anchor origin site.operation.riscvDelta).pc
  link : child.reg 1#5 = origin.pc + BitVec.ofNat 64 (off + 4)
  pointers : Pointers origin child
  argument0 : ∀ op, site.arguments[0]? = some op → child.reg 10#5 = op.address (layout origin)
  argument1 : ∀ op, site.arguments[1]? = some op → child.reg 11#5 = op.address (layout origin)
  argument2 : ∀ op, site.arguments[2]? = some op → child.reg 12#5 = op.address (layout origin)

structure Dispatch (origin s : CPU) (site : Site) (off : Nat) : Prop where
  trace : Replay riscvInstructions origin.pc s (observations (codes site off) s) (entered site off s)
  args : Entered origin (entered site off s) site off
  memory : (entered site off s).mem = s.mem

theorem dispatch {base : Addr} (c : Invocation base) {s : CPU} {site : Site} {off start : Nat}
    {rest : List (Site × Nat)} (ctx : Context c s) (ptr : Pointers c.cpu s)
    (pc : s.pc = c.cpu.pc + BitVec.ofNat 64 start)
    (checked : checkStages start ((site, off) :: rest) = true) :
    Dispatch c.cpu s site off := by
  simp only [checkStages, Bool.and_eq_true, beq_iff_eq] at checked
  obtain ⟨⟨advance, verified⟩, _⟩ := checked
  let args := runDecoded (arguments site) s
  have effect := prepared site s
  have atCall : args.pc = c.cpu.pc + BitVec.ofNat 64 off := by
    rw [effect.pc, pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact congrArg (fun i : Nat => c.cpu.pc + BitVec.ofNat 64 i) advance
  have replay := fragment_replay verified pc (ctx.mapped.code .wrapper) (ctx.mapped.grants .wrapper)
    (code_grants site off s)
  have exec : Crypto.P256.ModAdd.RISCV64.execute (codes site off) s = entered site off s := by
    change runDecoded (arguments site ++ [call site off]) s = _
    rw [run_append]
    rfl
  have link : (entered site off s).reg 1#5 = c.cpu.pc + BitVec.ofNat 64 (off + 4) := by
    change ((call site off).step args).reg 1#5 = _
    rw [call_link, atCall, BitVec.add_assoc, ← BitVec.ofNat_add]
  have preserves (r : Reg) (away : r ≠ 1#5) :
      (entered site off s).reg r = args.reg r := call_reg site off args r away
  refine ⟨exec ▸ replay, ⟨callee_pc atCall, link, ?_, ?_, ?_, ?_⟩, effect.memory⟩
  · exact ⟨(preserves 18#5 (by decide)).trans (effect.inp.trans ptr.input),
      (preserves 19#5 (by decide)).trans (effect.other.trans ptr.other),
      (preserves 20#5 (by decide)).trans (effect.line.trans ptr.line),
      (preserves 9#5 (by decide)).trans (effect.out.trans ptr.output),
      (preserves 2#5 (by decide)).trans (effect.stack.trans ptr.work)⟩
  · intro op slot
    exact (preserves 10#5 (by decide)).trans ((effect.argument0 _ slot).trans (ptr.address _))
  · intro op slot
    exact (preserves 11#5 (by decide)).trans ((effect.argument1 _ slot).trans (ptr.address _))
  · intro op slot
    exact (preserves 12#5 (by decide)).trans ((effect.argument2 _ slot).trans (ptr.address _))

end Crypto.BlsFp12MulLineStandard.RISCV64
