import Proofs.BlsFp12MulStandard.RISCVLinked

namespace Crypto.BlsFp12MulStandard.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access reg_put reg_zero reg_advance)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations runDecoded)
open Crypto.BlsFp6Mul.RISCV64 (address)
open Crypto.Poly1305.RISCV64 (scalar)

structure Pointers (origin current : CPU) : Prop where
  input : current.reg 18#5 = ((layout origin).base .input)
  other : current.reg 19#5 = ((layout origin).base .other)
  output : current.reg 9#5 = ((layout origin).base .result)
  work : current.reg 2#5 = ((layout origin).base .scratch)

def argAddress (s : CPU) (op : Pointer) : Addr :=
  s.reg (baseRegister op.group) + BitVec.ofNat 64 op.offset

private theorem pointer_offset (p : Pointer) : p.offset = (if p.group = .sums then 576 + 288 * p.index.val else 288 * p.index.val) := by
  cases p with
  | source x => cases x <;> rfl
  | target x => cases x <;> rfl

theorem Pointers.address {origin current : CPU} (h : Pointers origin current) (op : Pointer) :
    argAddress current op = op.address (layout origin) := by
  unfold argAddress Pointer.address Layout.address
  rw [pointer_offset]
  cases op.group <;> simp only [show (Group.input = Group.sums) = False by decide,
    show (Group.scratch = Group.sums) = False by decide, show (Group.other = Group.sums) = False by decide,
    show (Group.result = Group.sums) = False by decide, if_false, if_true]
  · change current.reg 18#5 + _ = _
    rw [h.input]
  · change current.reg 19#5 + _ = _
    rw [h.other]
  · change current.reg 2#5 + _ = _
    rw [h.work]
  · change current.reg 2#5 + _ = _
    rw [h.work]
    simp [layout, BitVec.ofNat_add, BitVec.add_assoc]
  · change current.reg 9#5 + _ = _
    rw [h.output]

def addrOp (r : Reg) (a : Pointer) : Op :=
  address r (baseRegister a.group) a.offset

private def addrState (s : CPU) (r : Reg) (a : Pointer) : CPU :=
  (s.advance (addrOp r a).width).put r (argAddress s a)

private theorem address_effect (s : CPU) (r : Reg) (a : Pointer) :
    (addrOp r a).step s = addrState s r a := by
  unfold addrOp address
  split
  · rename_i zero
    simp only [addrState, addrOp, address, argAddress, zero, if_true, BitVec.ofNat_eq_ofNat, BitVec.add_zero]
    change (s.advance 2).put r (s.reg 0#5 + s.reg (baseRegister a.group)) =
      (s.advance 2).put r (s.reg (baseRegister a.group))
    rw [show s.reg 0#5 = 0#64 from reg_zero s, BitVec.zero_add]
  · rename_i nonzero
    simp only [addrState, addrOp, address, if_neg nonzero]
    split <;> rfl

private theorem pure_argument (s : CPU) (r : Reg) (a : Pointer) :
    ((addrOp r a).accesses s).drop 1 = [] := by
  unfold addrOp address
  split
  · rfl
  · split <;> rfl

private theorem keeps_address (s : CPU) (r : Reg) (a b : Pointer)
    (safe : r = 10#5 ∨ r = 11#5 ∨ r = 12#5) :
    argAddress (addrState s r a) b = argAddress s b := by
  rcases safe with rfl | rfl | rfl <;> cases group : b.group <;>
    simp [argAddress, addrState, baseRegister, group, reg_put, reg_advance]

def argumentCodes (args : List Pointer) : List Op :=
  (List.zip [10#5,11#5,12#5] args).map fun (r, op) => addrOp r op

structure Prepared (args : List Pointer) (s t : CPU) : Prop where
  argument0 : ∀ a, args[0]? = some a → t.reg 10#5 = argAddress s a
  argument1 : ∀ a, args[1]? = some a → t.reg 11#5 = argAddress s a
  argument2 : ∀ a, args[2]? = some a → t.reg 12#5 = argAddress s a
  inp : t.reg 18#5 = s.reg 18#5
  other : t.reg 19#5 = s.reg 19#5
  out : t.reg 9#5 = s.reg 9#5
  stack : t.reg 2#5 = s.reg 2#5
  memory : t.mem = s.mem
  pc : t.pc = s.pc + BitVec.ofNat 64 (((argumentCodes args).map Op.width).sum)

private theorem prepared_binary (a b : Pointer) (s : CPU) :
    Prepared [a,b] s (runDecoded (argumentCodes [a,b]) s) := by
  change Prepared [a,b] s ((addrOp 11#5 b).step ((addrOp 10#5 a).step s))
  rw [address_effect, address_effect]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
  · intro x eq
    obtain rfl : a = x := Option.some.inj eq
    simp [addrState, reg_put, reg_advance]
  · intro x eq
    obtain rfl : b = x := Option.some.inj eq
    have kept := keeps_address s 10#5 a b (.inl rfl)
    simp only [addrState] at kept
    simp [addrState, reg_put, reg_advance, kept]
  · intro _ absent; contradiction
  · simp [addrState, reg_put, reg_advance]
  · simp [addrState, reg_put, reg_advance]
  · simp [addrState, reg_put, reg_advance]
  · simp [addrState, reg_put, reg_advance]
  · change s.pc + BitVec.ofNat 64 (addrOp 10#5 a).width + BitVec.ofNat 64 (addrOp 11#5 b).width = _
    simp only [argumentCodes, List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.add_zero, BitVec.ofNat_add, BitVec.add_assoc]

private theorem prepared_ternary (a b c : Pointer) (s : CPU) :
    Prepared [a,b,c] s (runDecoded (argumentCodes [a,b,c]) s) := by
  let current := runDecoded (argumentCodes [a,b]) s
  have ready := prepared_binary a b s
  change Prepared [a,b,c] s ((addrOp 12#5 c).step current)
  rw [address_effect]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ready.memory, ?_⟩
  · intro x eq
    simpa [addrState, reg_put, reg_advance] using ready.argument0 x eq
  · intro x eq
    simpa [addrState, reg_put, reg_advance] using ready.argument1 x eq
  · intro x eq
    obtain rfl : c = x := Option.some.inj eq
    have resolved : argAddress current c = argAddress s c := by
      change argAddress ((addrOp 11#5 b).step ((addrOp 10#5 a).step s)) c = _
      rw [address_effect, keeps_address _ _ _ _ (.inr (.inl rfl)),
        address_effect, keeps_address _ _ _ _ (.inl rfl)]
    simp [addrState, reg_put, reg_advance, resolved]
  · simpa [addrState, reg_put, reg_advance] using ready.inp
  · simpa [addrState, reg_put, reg_advance] using ready.other
  · simpa [addrState, reg_put, reg_advance] using ready.out
  · simpa [addrState, reg_put, reg_advance] using ready.stack
  · change current.pc + BitVec.ofNat 64 (addrOp 12#5 c).width = _
    rw [ready.pc]
    simp only [argumentCodes, List.zip_cons_cons, List.zip_nil_right, List.zip_nil_left,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, BitVec.ofNat_add, BitVec.add_assoc]

theorem prepared (site : Site) (s : CPU) : Prepared site.arguments s (runDecoded (arguments site) s) := by
  rcases site with ⟨i, op⟩
  cases op
  · exact prepared_ternary _ _ _ _
  · exact prepared_ternary _ _ _ _
  · exact prepared_binary _ _ _
  · exact prepared_ternary _ _ _ _

theorem argument_grants (site : Site) (s : CPU) : DataGrants (arguments site) s := by
  have shape : arguments site = argumentCodes site.arguments := rfl
  rw [shape]
  rcases site with ⟨i, op⟩
  cases op <;>
    simp only [argumentCodes, Site.arguments, Operation.first, Operation.second, Option.toList, List.cons_append, List.nil_append, List.zip_cons_cons, List.zip_nil_right, List.zip_nil_left,
      List.map_cons, List.map_nil, DataGrants, pure_argument, List.all_nil, true_and]

theorem call_step (site : Site) (off : Nat) (s : CPU) :
    (call site off).step s =
      { (s.put 1#5 (s.pc + 4#64)) with pc := s.pc + BitVec.ofInt 64 (site.operation.riscvDelta - off) } := rfl

end Crypto.BlsFp12MulStandard.RISCV64
