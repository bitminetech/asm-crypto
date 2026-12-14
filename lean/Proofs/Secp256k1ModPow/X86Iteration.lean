import Proofs.Secp256k1ModPow.X86Completed
import Proofs.Secp256k1ModPow.X86GateFrame
import Proofs.P256ModPow.Exponent

namespace Crypto.Secp256k1.ModPow.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.P256.ModMul.X86_64 (readLimbs)

structure RoundCode (base : Val) : Prop where
  wrapper : ∀ off < Crypto.Keccak256.byteLength instructions, canonical (base + BitVec.ofNat 64 off) = true
  multiply : canonical (base + BitVec.ofNat 64 multiplierOffset) = true

set_option maxRecDepth 14000 in
theorem RoundCode.return_site {base : Val} (h : RoundCode base) {s : Cpu} (site : ProductSite)
    (pc : s.rip = base + BitVec.ofNat 64 site.offset) :
    canonical (s.rip + BitVec.ofNat 64 (site.prepSize + 5)) = true := by
  rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h.wrapper _ (by cases site <;> decide +kernel)

def bitTaken (s : Cpu) : Bool :=
  let counter := (s.regs.get .r13).toNat
  (s.mem.readSize .q (s.regs.get .rbp + BitVec.ofNat 64 (8 * (counter / 64)))).getLsbD (counter % 64)

def gate (s : Cpu) : Cpu := execute examineBit s

def products (s : Cpu) : Cpu :=
  let squared := (savedSquare (ProductSite.square.out s))
  let tested := gate squared
  if bitTaken squared then ProductSite.multiply.out tested else tested

def cycle (s : Cpu) : Cpu := execute latch (products s)

structure GateEffect (s t : Cpu) (bit : Fin 256) : Prop where
  tested : bitTaken s = (s.mem.readSize .q (exponentAddress s bit)).getLsbD (bit.val % 64)
  pc : t.rip = if bitTaken s then s.rip + 22#64 else s.rip + 43#64
  live : t.ms = none
  memory : t.mem = s.mem
  kept : LoopRegisters s t

theorem gate_effect (s : Cpu) (i : Fin 256) (live : s.ms = none)
    (counter : s.regs.get .r13 = BitVec.ofNat 64 i.val) (target : canonical (s.rip + 43#64) = true) :
    GateEffect s (gate s) i := by
  obtain ⟨pc, alive, mem⟩ := branch_effect s i live counter target
  have test : bitTaken s = (s.mem.readSize .q (exponentAddress s i)).getLsbD (i.val % 64) := by
    have bound : i.val < 2 ^ 64 := by have := i.isLt; omega
    rw [bitTaken, counter, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound, exponentAddress]
  have keep (r : GPR) (a : r ≠ .rax) (c : r ≠ .rcx) : (gate s).regs.get r = s.regs.get r :=
    gate_register r a c alive
  exact ⟨test, test ▸ pc, alive, mem, ⟨keep .rsp (by decide) (by decide), keep .rbx (by decide) (by decide),
    keep .rbp (by decide) (by decide), keep .r12 (by decide) (by decide), keep .r13 (by decide) (by decide)⟩⟩

structure Products (s t : Cpu) : Prop where
  pc : t.rip = s.rip + 106#64
  live : t.ms = none
  kept : LoopRegisters s t
  ready : RoundReady t
  base : multiplicand t = multiplicand s
  table : tableModulus t = tableModulus s
  exponent : exponentValue t = exponentValue s
  frame : ∀ p, ¬(nestedStack s).Contains p → ¬(resultSlot s).Contains p → ¬(squareSlot s).Contains p → t.mem.read p = s.mem.read p

set_option maxRecDepth 14000 in
set_option maxHeartbeats 5200000 in
theorem products_effect {base : Val} (h : RoundCode base) (s : Cpu) (i : Fin 256)
    (pc : s.rip = base + 103#64) (live : s.ms = none) (counter : s.regs.get .r13 = BitVec.ofNat 64 i.val)
    (ready : RoundReady s) : Products s (products s) ∧
      accumulator (products s) =
        (if bitTaken ((savedSquare (ProductSite.square.out s))) then
          Crypto.P256.ModMul.referenceValue (tableModulus s)
            (Crypto.P256.ModMul.referenceValue (tableModulus s) (accumulator s) (accumulator s)) (multiplicand s)
        else Crypto.P256.ModMul.referenceValue (tableModulus s) (accumulator s) (accumulator s)) := by
  let sq := (savedSquare (ProductSite.square.out s))
  let tested := gate sq
  have entered := ProductSite.square.child_entry s base live pc h.multiply
  have sqDone := (ProductSite.square.product_effect entered ready (h.return_site .square pc)).completed ready
  have sqRegs := sqDone.loop_registers
  have sqAfter := sqDone.ready
  have sqInput := sqDone.inputs
  have endPC : sq.rip + 43#64 = base + 209#64 := by
    rw [show sq.rip = _ from sqDone.pc, pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have admissible : canonical (sq.rip + 43#64) = true := by
    rw [endPC]
    exact h.wrapper 209 (by decide +kernel)
  have go := gate_effect sq i sqDone.live (sqRegs.index.trans counter) admissible
  have gtRegs := sqRegs.trans go.kept
  have next := go.kept.same_ready go.memory sqAfter
  have same := go.kept.unchanged go.memory
  have testedValue : accumulator tested = Crypto.P256.ModMul.referenceValue (tableModulus s) (accumulator s) (accumulator s) := by
    change (readLimbs tested.mem (resultSlot tested).base).value = _
    rw [go.memory, go.kept.result]
    exact sqDone.value
  have testedFrame (p : Val) (stack : ¬(nestedStack s).Contains p) (output : ¬(resultSlot s).Contains p) (tmp : ¬(squareSlot s).Contains p) :
      tested.mem.read p = s.mem.read p := by
    rw [show tested.mem = _ from go.memory]
    exact sqDone.frame p stack output tmp
  have gatePC := go.pc
  unfold products
  change Products s (if bitTaken sq then ProductSite.multiply.out tested else tested) ∧
    accumulator (if bitTaken sq then ProductSite.multiply.out tested else tested) = _
  cases chosen : bitTaken sq
  · simp only [Bool.false_eq_true, if_false, chosen] at gatePC ⊢
    have path : tested.rip = s.rip + 106#64 := by
      rw [gatePC, show sq.rip = _ from sqDone.pc, BitVec.add_assoc]
      rfl
    exact ⟨⟨path, go.live, gtRegs, next, same.base.trans sqInput.base,
      same.modulus.trans sqInput.modulus, same.exponent.trans sqInput.exponent, testedFrame⟩, testedValue⟩
  · simp only [chosen, if_true] at gatePC ⊢
    have sitePC : tested.rip = base + BitVec.ofNat 64 ProductSite.multiply.offset := by
      rw [gatePC, show sq.rip = _ from sqDone.pc, pc, BitVec.add_assoc, BitVec.add_assoc]
      rfl
    have entered := ProductSite.multiply.child_entry tested base go.live sitePC h.multiply
    have mul := ProductSite.multiply.product_effect entered next (h.return_site .multiply sitePC)
    have current := mul.stable_inputs next.layout
    refine ⟨⟨?_, mul.live, gtRegs.trans mul.loop_registers, mul.next_ready next,
      current.base.trans (same.base.trans sqInput.base),
      current.modulus.trans (same.modulus.trans sqInput.modulus),
      current.exponent.trans (same.exponent.trans sqInput.exponent), ?_⟩, ?_⟩
    · rw [mul.pc, gatePC, show sq.rip = _ from sqDone.pc, BitVec.add_assoc, BitVec.add_assoc]
      rfl
    · intro p stack output tmp
      have area : nestedStack tested = nestedStack s := by rw [nestedStack, nestedStack, gtRegs.work_area]
      exact (mul.frame p (by rwa [area]) (show ¬(resultSlot tested).Contains p by rwa [gtRegs.result])).trans (testedFrame p stack output tmp)
    · have baseWord : (readLimbs tested.mem (ProductSite.multiply.operandSlot tested).base).value = multiplicand s :=
        same.base.trans sqInput.base
      have spare : (readLimbs tested.mem (ProductSite.multiply.leftSlot tested).base).value = accumulator tested := by
        change temporary tested = _
        unfold temporary accumulator
        rw [go.memory, go.kept.square_slot, go.kept.result]
        exact sqDone.retained
      change (readLimbs _ (ProductSite.multiply.dstSlot _).base).value = _
      rw [mul.value, spare, same.modulus, sqInput.modulus, testedValue, baseWord]

end Crypto.Secp256k1.ModPow.X86_64
