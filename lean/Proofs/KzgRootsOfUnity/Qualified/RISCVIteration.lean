import Proofs.KzgRootsOfUnity.Qualified.RISCVProductResources

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.Qualified.RISCV64

open Crypto.RISCV64 (Addr CPU Access Reg)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.Kzg.FrPow.RISCV64 (framed)
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.Kzg.FrPow.RISCV64 (block_read_same)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open EthLib.Cryptography.Bls (Fr)

def initialBound : Nat := 250 + Crypto.Kzg.FrFromU64.RISCV64.stepBound + Crypto.Kzg.FrPow.RISCV64.serialBound

structure LoopStart (base : Addr) (s t : CPU) (order i : Nat) : Prop where
  path : ∃ events : List (List Access), events.length ≤ initialBound + 1000 * (i - 1) ∧ LinkedReplay base s events t
  pc : t.pc = base + 0xbc#64
  stack : t.reg 2#5 = locals s
  table : t.reg 9#5 = s.reg 11#5
  orderReg : t.reg 18#5 = BitVec.ofNat 64 order
  index : t.reg 19#5 = BitVec.ofNat 64 i
  point : (readLimbs t.mem (localPoint s).base).value = encodeValue (root order)
  written : Prefix t.mem (s.reg 11#5) order i
  saves : ∀ p, (savedArea s).Contains p → t.mem.cells p = (framed 80 s).mem.cells p

theorem FirstValue.loop_start {base : Addr} {s first t : CPU} {order : Nat} (r : FirstValue base s first t order)
    (saved : ∀ p, (savedArea s).Contains p → t.mem.cells p = (framed 80 s).mem.cells p) :
    LoopStart base s t order 1 :=
  ⟨by simpa using r.path, r.pc, r.stack, r.table, r.orderReg, r.index, r.point, r.written, saved⟩

def iterationState (s : CPU) := afterLatch (productOutput (calledProduct s))

def iterationEvents (s : CPU) :=
  ((observations [guard] s ++
    observations (loopArguments ++ [nearCall riscvMultiplyDelta riscvMultiplyCall]) (afterGuard s)) ++
    Crypto.Poly1305.RISCV64.observations Crypto.Kzg.FrMul.RISCV64.program (calledProduct s)) ++
    observations advanceIndex (productOutput (calledProduct s))

structure Iteration (base : Addr) (s t out : CPU) (order i : Nat) : Prop where
  path : LinkedReplay base t (iterationEvents t) out
  next : LoopStart base s out order (i + 1)
  bound : (iterationEvents t).length ≤ 1000
  frame : ∀ p, ¬(productStack s).Contains p → ¬(element (s.reg 11#5) i).Contains p →
    out.mem.cells p = t.mem.cells p

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6500000 in
theorem iterate {base : Addr} {s t : CPU} {order i : Nat} (c : ScopedInvocation base s order)
    (current : LoopStart base s t order i) (positive : 0 < i) (more : i < order) (fits : order ≤ 2 ^ 32) :
    Iteration base s t (iterationState t) order i := by
  obtain ⟨prior, priorBound, before⟩ := current.path
  have testPc := guard_pc current.pc current.index current.orderReg more.le fits
  rw [if_neg more.ne] at testPc
  have checked := fragment_replay loop_fragments.1 current.pc
    (before.keeps_code c.code) (before.keep_fetch c.root_fetch) (by exact ⟨rfl, trivial⟩)
  have throughGuard := before.append checked
  have argsPath := fragment_replay loop_fragments.2.1 testPc
    (throughGuard.keeps_code c.code) (throughGuard.keep_fetch c.root_fetch)
    (by exact ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩)
  have front := checked.append argsPath
  have full := before.append front
  have arguments := product_args current.pc current.index current.orderReg positive more fits
  let called := calledProduct t
  have rootRead : (readLimbs called.mem (localPoint s).base).value = encodeValue (root order) := by
    rw [show called.mem = t.mem from arguments.memory]
    exact current.point
  have invocation : ProductData base called :=
    product_data c full arguments current.stack current.table more rootRead
  have left : (readLimbs called.mem (Crypto.Kzg.FrMul.RISCV64.leftRegion called).base).value =
      encodeValue (Fr.powNat (root order) (i - 1)) := by
    change (readLimbs called.mem (called.reg 10#5)).value = _
    rw [arguments.previous, current.table, arguments.memory]
    exact current.written _ (by omega)
  have right : (readLimbs called.mem (Crypto.Kzg.FrMul.RISCV64.rightRegion called).base).value =
      encodeValue (root order) := by
    change (readLimbs called.mem (called.reg 11#5)).value = _
    rw [arguments.root, current.stack]
    exact rootRead
  have native : ProductResult base called (productOutput called)
      (Fr.powNat (root order) (i - 1)) (root order) :=
    invocation.execute (Fr.powNat (root order) (i - 1)) (root order) left right
  have issued := front.append native.path
  have complete := before.append issued
  have returned : (productOutput called).pc = base + 0xd0#64 := native.pc.trans arguments.link
  have last := fragment_replay loop_fragments.2.2 returned
    (complete.keeps_code c.code) (complete.keep_fetch c.root_fetch) (by exact ⟨rfl, rfl, trivial⟩)
  let out := iterationState t
  have outMem : out.mem = (productOutput called).mem := latch_memory _
  have outPc : out.pc = base + 0xbc#64 := by
    change (afterLatch (productOutput called)).pc = _
    rw [latch_pc, returned, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have keep (r : Reg) (held : r ∈ ([9#5, 18#5] : List Reg)) : out.reg r = t.reg r := by
    have latch := kept_register advanceIndex (productOutput called) r
    have member : r ∈ ([9#5, 18#5, 19#5] : List Reg) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at held ⊢
      exact held.elim Or.inl (fun h => .inr (.inl h))
    have saved := native.saved r member
    have prepared := arguments.kept r member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at held
    rcases held with rfl | rfl <;> exact (latch (by decide +kernel)).trans (saved.trans prepared)
  have savedStack : (productOutput called).reg 2#5 = called.reg 2#5 := native.stack
  have stack : out.reg 2#5 = locals s :=
    (kept_register advanceIndex (productOutput called) 2#5 (by decide +kernel)).trans
      (savedStack.trans (arguments.stack.trans current.stack))
  have index : out.reg 19#5 = BitVec.ofNat 64 (i + 1) := by
    change (afterLatch (productOutput called)).reg 19#5 = _
    have saved : (productOutput called).reg 19#5 = t.reg 19#5 :=
      (native.saved 19#5 (by simp)).trans (arguments.kept 19#5 (by simp))
    rw [latch_index, saved, current.index, BitVec.ofNat_add]
  have destPlace : Crypto.Kzg.FrMul.RISCV64.resultRegion called = element (s.reg 11#5) i := by
    change (⟨called.reg 12#5, 32⟩ : Region) = _
    rw [arguments.dest, current.table]
    rfl
  have localStack : Crypto.Kzg.FrMul.RISCV64.stackRegion called = productStack s := by
    change (⟨called.reg 2#5 - 80#64, 80⟩ : Region) =
      regionSlice (stackArea s) 208 80
    rw [arguments.stack, current.stack]
    rw [stackArea, Crypto.HMACSHA256.stackRegion_slice _ _ _ _ (by decide)]
    change (⟨s.reg 2#5 - 192#64 - 80#64, 80⟩ : Region) = _
    rw [BitVec.sub_sub]
    rfl
  have leaves (p : Addr) (away : ¬(productStack s).Contains p) (other : ¬(element (s.reg 11#5) i).Contains p) :
      out.mem.cells p = t.mem.cells p := by
    have awayCall : ¬(Crypto.Kzg.FrMul.RISCV64.stackRegion called).Contains p := by
      rw [localStack]
      exact away
    have otherCall : ¬(Crypto.Kzg.FrMul.RISCV64.resultRegion called).Contains p := by
      rw [destPlace]
      exact other
    have kept : (productOutput called).mem.cells p = called.mem.cells p :=
      native.frame p awayCall otherCall
    rw [outMem]
    exact kept.trans (congrArg (fun m => m.cells p) arguments.memory)
  have value : (readLimbs out.mem (element (s.reg 11#5) i).base).value =
      encodeValue (Fr.powNat (root order) i) := by
    rw [outMem, ← destPlace, ← next_power order i positive]
    exact native.value
  have stored : Prefix out.mem (s.reg 11#5) order (i + 1) :=
    prefix_step c.tableValid more current.written value (fun p hit other =>
      leaves p (fun touched => c.stackTable p
        ⟨regionSlice_inside _ _ _ c.stack_valid (by change 208 + 80 ≤ 480; decide) p touched, hit⟩) other)
  have outerSaves (p : Addr) (member : (savedArea s).Contains p) :
      out.mem.cells p = (framed 80 s).mem.cells p := by
    apply (leaves p ?_ ?_).trans (current.saves p member)
    · exact fun touched => regionSlices_disjoint _ 208 80 368 104 c.stack_valid
        (by decide) (by change 368 + 104 ≤ 480; decide) p ⟨touched, member⟩
    · exact fun hit => c.stackTable p
        ⟨regionSlice_inside _ _ _ c.stack_valid (by change 368 + 104 ≤ 480; decide) p member,
          element_contains c.tableValid more hit⟩
  have rootValue : (readLimbs out.mem (localPoint s).base).value = encodeValue (root order) := by
    have area := point_slice s
    have valid : (localPoint s).Valid := by
      rw [show localPoint s = _ from area]
      exact regionSlice_valid _ _ _ c.stack_valid (by change 320 + 32 ≤ 480; decide)
    have same : readLimbs out.mem (localPoint s).base = readLimbs t.mem (localPoint s).base := by
      apply block_read_same _ valid (by change 32 ≤ 32; decide)
      intro p member
      have slot : (regionSlice (stackArea s) 320 32).Contains p := by rwa [← area]
      apply leaves p
      · exact fun touched => regionSlices_disjoint _ _ _ _ _ c.stack_valid
          (by change 208 + 80 ≤ 320; decide) (by change 320 + 32 ≤ 480; decide) p ⟨touched, slot⟩
      · exact fun hit => c.stackTable p
          ⟨regionSlice_inside _ _ _ c.stack_valid (by change 320 + 32 ≤ 480; decide) p slot,
            element_contains c.tableValid more hit⟩
    rw [same]
    exact current.point
  have productLength (ops : List Crypto.Poly1305.RISCV64.Op) (u : CPU) :
      (Crypto.Poly1305.RISCV64.observations ops u).length = ops.length := by
    induction ops generalizing u with
    | nil => rfl
    | cons op tail ih => exact congrArg (· + 1) (ih (op.step u))
  have iterationBound : ((observations [guard] t ++
      observations (loopArguments ++ [nearCall riscvMultiplyDelta riscvMultiplyCall]) (afterGuard t) ++
      Crypto.Poly1305.RISCV64.observations Crypto.Kzg.FrMul.RISCV64.program called) ++
      observations advanceIndex (productOutput called)).length ≤ 1000 := by
    simp only [List.length_append, observations_length, productLength]
    decide +kernel
  have total : LinkedReplay base s (prior ++ iterationEvents t) (iterationState t) := by
    simpa only [iterationEvents, List.append_assoc] using complete.append last
  have totalBound : (prior ++ iterationEvents t).length ≤ initialBound + 1000 * (i + 1 - 1) := by
    rw [List.length_append]
    exact Nat.le_trans (Nat.add_le_add priorBound iterationBound) (by omega)
  refine ⟨issued.append last, ⟨⟨_, totalBound, total⟩, outPc, stack, ?_, ?_, index, rootValue, stored, outerSaves⟩, iterationBound, leaves⟩
  · exact (keep 9#5 (by simp)).trans current.table
  · exact (keep 18#5 (by simp)).trans current.orderReg

end Crypto.Kzg.RootsOfUnity.Qualified.RISCV64
