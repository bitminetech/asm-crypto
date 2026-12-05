import Proofs.BlsFp12Mul.RISCVArguments

namespace Crypto.BlsFp12Mul.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access reg_put reg_zero)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations runDecoded run_append)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay fragment_replay)
open Crypto.Poly1305.RISCV64 (scalar)

private theorem arg_grants (site : Site) (s : CPU) : DataGrants (arguments site) s := by
  rcases site with ⟨i, op⟩
  have pure (d r : Reg) (off : Nat) (q : CPU) :
      ((address d r off).accesses q).drop 1 = [] := by
    unfold address
    split
    · rfl
    · split <;> rfl
  cases op <;>
    simp only [out_instruction, Operation.inputs, List.zip_cons_cons, List.zip_nil_right, List.zip_nil_left,
      List.map_cons, List.map_nil, DataGrants, pure, List.all_nil, true_and]

private theorem all_grants (site : Site) (off : Nat) (s : CPU) :
    DataGrants (arguments site ++ [call site off]) s := by
  rw [Crypto.AES128CTR.RISCV64.data_grants_append]
  refine ⟨arg_grants site s, ?_⟩
  change (((call site off).accesses (runDecoded (arguments site) s)).drop 1).all
    (Access.permitted (runDecoded (arguments site) s).mem) = true ∧ True
  exact ⟨rfl, trivial⟩

private theorem call_reg (site : Site) (offset : Nat) (s : CPU) (r : Reg)
    (notLink : r ≠ 1#5) : ((call site offset).step s).reg r = s.reg r := by
  rw [call_state]
  change (s.put 1#5 (s.pc + 4#64)).reg r = _
  simp only [reg_put, if_neg notLink]
  split
  · rename_i h
    rw [h, reg_zero]
  · rfl

private theorem call_link (site : Site) (offset : Nat) (s : CPU) :
    ((call site offset).step s).reg 1#5 = s.pc + 4#64 := by
  rw [call_state]
  change (s.put 1#5 (s.pc + 4#64)).reg 1#5 = _
  rw [reg_put, if_neg (by decide), if_pos rfl]

structure Located (initial child : CPU) (site : Site) : Prop where
  pc : child.pc = (anchor initial site.operation.callee).pc
  output : child.reg 10#5 = site.output.address (layout initial)
  first : child.reg 11#5 = (Operation.firstArg site.operation).address (layout initial)
  second : ∀ a, Operation.secondArg site.operation = some a → child.reg 12#5 = a.address (layout initial)
  stack : child.reg 2#5 = (layout initial).work
  link : (child.reg 1#5).toNat % 2 = 0

structure Dispatch (initial s child : CPU) (site : Site) (offset : Nat) (events : List (List Access)) : Prop where
  trace : Replay riscvInstructions initial.pc s events child
  path : Path initial s events child
  placed : Located initial child site
  pointer : Pointers initial child
  ret : child.reg 1#5 = initial.pc + BitVec.ofNat 64 (offset + 4)
  sameMem : child.mem = s.mem

theorem Pointers.address {start curr : CPU} (p : Pointers start curr) (a : Operand) :
    curr.reg (baseReg a) + BitVec.ofNat 64 a.offset = a.address (layout start) := by
  cases a with
  | left i =>
    change curr.reg 18#5 + _ = _
    rw [show curr.reg 18#5 = (layout start).left from p.left]; rfl
  | right i =>
    change curr.reg 19#5 + _ = _
    rw [show curr.reg 19#5 = (layout start).right from p.right]; rfl
  | scratch i =>
    change curr.reg 2#5 + _ = _
    rw [show curr.reg 2#5 = (layout start).work from p.work]; rfl

def alignSites (sites : List (Site × Nat)) : Bool :=
  sites.all fun (_, off) => decide (off % 2 = 0)

theorem aligned_sites : alignSites stages = true := by decide +kernel

theorem dispatch {base : Addr} (c : Invocation base) {s : CPU} {site : Site} {off pos : Nat}
    {tail : List (Site × Nat)} (mapped : Placed c.cpu s) (ptr : Pointers c.cpu s)
    (pc : s.pc = c.cpu.pc + BitVec.ofNat 64 pos)
    (even : off % 2 = 0)
    (cert : checkStages pos ((site, off) :: tail) = true) :
    Dispatch c.cpu s (enterSite site off s) site off (observations (arguments site ++ [call site off]) s) := by
  have checks := cert
  simp only [checkStages, Bool.and_eq_true, beq_iff_eq] at checks
  let args := callArguments site s
  let child := enterSite site off s
  have p := prepare site s
  have atCall : args.pc = c.cpu.pc + BitVec.ofNat 64 off := by
    rw [p.pc, pc, BitVec.add_assoc, ← BitVec.ofNat_add, checks.1.1]
  have replay : Replay riscvInstructions c.cpu.pc s
      (observations (arguments site ++ [call site off]) s) child := by
    have path := fragment_replay checks.1.2 pc (mapped.image .wrapper) (mapped.grants .wrapper)
      (all_grants _ _ _)
    have exec : Crypto.P256.ModAdd.RISCV64.execute (arguments site ++ [call site off]) s = child := by
      change runDecoded (arguments site ++ [call site off]) s = child
      rw [run_append]
      rfl
    rw [exec] at path
    exact path
  have route : Path c.cpu s (observations (arguments site ++ [call site off]) s) child := by
    simpa only [List.append_nil] using Path.segment .wrapper replay (.nil _)
  have afterLink : child.reg 1#5 = c.cpu.pc + BitVec.ofNat 64 (off+4) := by
    change ((call site off).step args).reg 1#5 = _
    rw [call_link, atCall, BitVec.add_assoc, ← BitVec.ofNat_add]
  have afterStack : child.reg 2#5 = (layout c.cpu).work :=
    (call_reg site off args 2#5 (by decide)).trans (p.stack.trans ptr.work)
  refine ⟨replay, route, ⟨call_pc atCall, ?_, ?_, ?_, afterStack, ?_⟩, ⟨?_, ?_, ?_, afterStack⟩,
    afterLink, ?_⟩
  · change ((call site off).step args).reg 10#5 = _
    rw [call_reg _ _ _ _ (by decide), p.output]
    rcases site with ⟨dst, op⟩
    cases dst with
    | scratch j =>
      change s.reg 2#5 + _ = _
      rw [show s.reg 2#5 = (layout c.cpu).work from ptr.work]
      rfl
    | low =>
      change s.reg 9#5 + 0#64 = _
      rw [show s.reg 9#5 = (layout c.cpu).result from ptr.result, BitVec.add_zero]
      rfl
  · change ((call site off).step args).reg 11#5 = _
    rw [call_reg _ _ _ _ (by decide), p.first]; exact ptr.address _
  · intro b chosen
    change ((call site off).step args).reg 12#5 = _
    rw [call_reg _ _ _ _ (by decide), p.second b chosen]; exact ptr.address _
  · rw [afterLink, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64),
      Nat.add_mod, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64)]
    have e := mapped.even .wrapper
    change c.cpu.pc.toNat % 2 = 0 at e
    omega
  · exact (call_reg _ _ _ 9#5 (by decide)).trans (p.dst.trans ptr.result)
  · exact (call_reg _ _ _ 18#5 (by decide)).trans (p.left.trans ptr.left)
  · exact (call_reg _ _ _ 19#5 (by decide)).trans (p.right.trans ptr.right)
  · change ((call site off).step args).mem = s.mem
    rw [call_state]
    exact p.mem

end Crypto.BlsFp12Mul.RISCV64
