import Proofs.Ed25519FePow.RISCV64FreshChildSail
import Proofs.Ed25519FePow.RISCV64FreshCopy
import Proofs.Ed25519FePow.ExponentWords

namespace Crypto.Ed25519.FePow.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText BorrowedSailTrace observePolyCode)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.X25519.Add.RISCV64 (memoryWords)
open Crypto.HMACSHA256.ARM64 (writeWords_outside read64_eq_of_cells)
open Crypto.ARM64.Imported (bv_add_sub_add_left caller_region_contains_offset)
open EthLib.Base.ByteOrder (ofLE)

def initialValue (s : CPU) := fieldAt s (s.reg 2#5)
def accumulator (s : CPU) := fieldAt s (s.reg 2#5 + 32#64)
def squaredValue (s : CPU) := fieldAt s (s.reg 2#5 + 64#64)
def exponentValue (s : CPU) := ofLE (fieldAt s (s.reg 11#5))

def probed (s : CPU) := exponentProbe (mulOutput true s)
def joined (s : CPU) :=
  if exponentBit (mulOutput true s) then productJoin (mulOutput false (probed s)) else copiedSquare (probed s)
def advanced (s : CPU) := exponentAdvance (joined s)

def joinedEvents (e : Nat) (i : Fin 255) (s : CPU) : List (List Access) :=
  (childEvents true s ++ probeEvents (mulOutput true s)) ++
    if e.testBit i.val then
      childEvents false (probed s) ++ [[.fetch (mulOutput false (probed s)).pc 2]]
    else observePolyCode powerSquareCopy (probed s)

def roundEvents (e : Nat) (i : Fin 255) (s : CPU) : List (List Access) :=
  joinedEvents e i s ++ [[.fetch (joined s).pc 2], [.fetch ((joined s).pc + 2#64) 4]]

structure Working {base : Addr} (c : Invocation base) (s : CPU) : Prop where
  stack : s.reg 2#5 = localStack c.cpu
  dest : s.reg 8#5 = c.cpu.reg 12#5
  table : s.reg 18#5 = c.cpu.reg 11#5
  wrapper : CallerText instructions base 196 s
  child : CallerText Crypto.Ed25519.FeMul.RISCV64.instructions (base + 400#64) 670 s
  scratch : ByteArea s (stackRegion c.cpu).base 272
  scopeRights : ScopedPermissions (scope base c.cpu) s.mem
  exponentRead : ∀ j : Fin 4, ExponentWordMemory s (c.cpu.reg 11#5 + BitVec.ofNat 64 (8 * j.val))
  exponentWords : ∀ j : Fin 4,
    s.mem.read64 (c.cpu.reg 11#5 + BitVec.ofNat 64 (8 * j.val)) = exponentWord (exponentValue c.cpu) j.val

structure RoundStart {base : Addr} (c : Invocation base) (i : Fin 255) (s : CPU) : Prop where
  pc : s.pc = base + 70#64
  count : s.reg 9#5 = BitVec.ofNat 64 i.val
  working : Working c s

structure RoundPreserved (s : CPU) (p : Addr) : Prop where
  scratch : 64 ≤ (p - (s.reg 2#5 - 64#64)).toNat
  acc : 32 ≤ (p - (s.reg 2#5 + 32#64)).toNat
  square : 32 ≤ (p - (s.reg 2#5 + 64#64)).toNat

theorem field_eq_cells (s t : CPU) (a : Addr)
    (same : ∀ j : Fin 32, s.mem.cells (a + BitVec.ofNat 64 j.val) = t.mem.cells (a + BitVec.ofNat 64 j.val)) :
    fieldAt s a = fieldAt t a := by
  have word (i : Fin 4) : s.mem.read64 (a + BitVec.ofNat 64 (8 * i.val)) =
      t.mem.read64 (a + BitVec.ofNat 64 (8 * i.val)) := by
    apply read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact same ⟨8 * i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩
  unfold fieldAt memoryWords
  congr 2
  · have h := word 0
    change s.mem.read64 (a + 0#64) = t.mem.read64 (a + 0#64) at h
    simpa only [BitVec.add_zero] using h
  · exact word 1
  · exact word 2
  · exact word 3

theorem stack_slot_offset (s : CPU) (off n : Nat) (within : off + n ≤ 208) :
    localStack s + BitVec.ofNat 64 off = (stackRegion s).base + BitVec.ofNat 64 (64 + off) := by
  rw [localStack_from_bottom, BitVec.add_assoc, BitVec.ofNat_add]

theorem Working.propagate {base : Addr} {c : Invocation base} {s t : CPU} {seen : List (List Access)}
    (w : Working c s) (run : BorrowedSailTrace (scope base c.cpu).protected s seen t)
    (sp : t.reg 2#5 = s.reg 2#5) (out : t.reg 8#5 = s.reg 8#5) (table : t.reg 18#5 = s.reg 18#5) :
    Working c t := by
  refine ⟨sp.trans w.stack, out.trans w.dest, table.trans w.table, w.wrapper.native run, w.child.native run,
    area_after run w.scratch, w.scopeRights.preserved run.permissions, ?_, ?_⟩
  · intro j
    have word := w.exponentRead j
    exact ⟨word.ram, word.aligned, run.keepsRead _ _ word.read⟩
  · intro j
    refine (read64_eq_of_cells _ (fun k => ?_)).trans (w.exponentWords j)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have there := caller_region_contains_offset (exponentRegion c.cpu) c.exponentRAM.noWrap (8 * j.val + k.val)
      (by have := j.isLt; have := k.isLt; change 8 * j.val + k.val < 32; omega)
    exact readonly_cell run w.scopeRights _ (fun h =>
      h.elim (fun stack => c.stackExponent _ ⟨stack, there⟩) (fun dst => c.outputExponent _ ⟨dst, there⟩))

theorem scalar_preserves_original (s : CPU) (j : Fin 32) :
    RoundPreserved s (s.reg 2#5 + BitVec.ofNat 64 j.val) := by
  have cancel : s.reg 2#5 + BitVec.ofNat 64 j.val - (s.reg 2#5 - 64#64) =
      64#64 + BitVec.ofNat 64 j.val := by bv_omega
  refine ⟨?_, ?_, ?_⟩
  · rw [cancel]
    exact (show ∀ q : Fin 32, 64 ≤ (64#64 + BitVec.ofNat 64 q.val).toNat by decide +kernel) j
  · rw [bv_add_sub_add_left]
    exact (show ∀ q : Fin 32, 32 ≤ (BitVec.ofNat 64 q.val - 32#64).toNat by decide +kernel) j
  · rw [bv_add_sub_add_left]
    exact (show ∀ q : Fin 32, 32 ≤ (BitVec.ofNat 64 q.val - 64#64).toNat by decide +kernel) j

theorem probe_limb (s : CPU) (i : Fin 255) (count : s.reg 9#5 = BitVec.ofNat 64 i.val) :
    probeAddress s = s.reg 18#5 + BitVec.ofNat 64 (8 * (i.val / 64)) := by
  have table : ∀ j : Fin 255, ((BitVec.ofNat 64 j.val >>> 6) <<< 3) =
      BitVec.ofNat 64 (8 * (j.val / 64)) := by decide +kernel
  rw [probeAddress, count, table, BitVec.add_comm]

theorem child_carries (square : Bool) (s : CPU) :
    (mulOutput square s).reg 8#5 = s.reg 8#5 ∧
      (mulOutput square s).reg 9#5 = s.reg 9#5 ∧
      (mulOutput square s).reg 18#5 = s.reg 18#5 :=
  ⟨mulOutput_preserved square s _ (by decide) (by decide),
    mulOutput_preserved square s _ (by decide) (by decide),
    mulOutput_preserved square s _ (by decide) (by decide)⟩

structure ProbeFacts {base : Addr} (c : Invocation base) (i : Fin 255) (s : CPU) : Prop where
  work : Working c (probed s)
  counter : (probed s).reg 9#5 = BitVec.ofNat 64 i.val
  pc : (probed s).pc = base + (if (exponentValue c.cpu).testBit i.val then 104#64 else 116#64)
  decision : exponentBit (mulOutput true s) = (exponentValue c.cpu).testBit i.val
  source : initialValue (probed s) = initialValue s
  value : squaredValue (probed s) = Crypto.Ed25519.FeMul.reference (accumulator s) (accumulator s)
  kept : ∀ p, RoundPreserved s p → (probed s).mem.cells p = s.mem.cells p

attribute [local irreducible] mulOutput

set_option maxHeartbeats 1900000 in
theorem square_probe {base : Addr} {c : Invocation base} {i : Fin 255} {s : CPU} (start : RoundStart c i s) :
    BorrowedSailTrace (scope base c.cpu).protected s
      (childEvents true s ++ probeEvents (mulOutput true s)) (probed s) ∧ ProbeFacts c i s := by
  let sq := mulOutput true s
  let w := start.working
  have site : ChildSite c true s := ⟨start.pc, w.stack, w.wrapper, w.child, w.scratch⟩
  have call := site.trace w.scopeRights
  have fx := mulOutput_exact true s
  have carried := child_carries true s
  have mid := w.propagate call fx.2.2.1 carried.1 carried.2.2
  let j : Fin 4 := ⟨i.val / 64, by have := i.isLt; omega⟩
  have idx := carried.2.1.trans start.count
  have ptr : probeAddress sq = c.cpu.reg 11#5 + BitVec.ofNat 64 (8 * j.val) := by
    rw [probe_limb _ i idx, mid.table]
  have word : ExponentWordMemory sq (probeAddress sq) := by rw [ptr]; exact mid.exponentRead j
  have value : sq.mem.read64 (sq.reg 18#5 + BitVec.ofNat 64 (8 * (i.val / 64))) =
      exponentWord (exponentValue c.cpu) (i.val / 64) := by
    rw [mid.table]
    exact mid.exponentWords j
  have seen := probe_trace mid.wrapper site.out_pc c.even word mid.scopeRights
  have probe := exponentProbe_effect sq
  have decision := exponent_value sq i (exponentValue c.cpu) idx value
  have total := call.append seen
  have rsp : (probed s).reg 2#5 = s.reg 2#5 := probe.stack.trans fx.2.2.1
  have keep (p : Addr) (outside : RoundPreserved s p) : (probed s).mem.cells p = s.mem.cells p := by
    change (exponentProbe sq).mem.cells p = _
    rw [probe.memory]
    exact mulOutput_frame true s p outside.scratch outside.square
  refine ⟨total, ⟨mid.propagate seen probe.stack probe.target probe.exponent,
    probe.counter.trans idx, ?_, decision, ?_, ?_, keep⟩⟩
  · change (exponentProbe sq).pc = _
    rw [probe.pc, decision, show sq.pc = base + 80#64 from site.out_pc, BitVec.add_assoc]
    cases (exponentValue c.cpu).testBit i.val <;> rfl
  · unfold initialValue
    rw [rsp]
    exact field_eq_cells _ _ _ (fun j => keep _ (scalar_preserves_original _ j))
  · have sqValue : fieldAt sq (s.reg 2#5 + 64#64) =
        Crypto.Ed25519.FeMul.reference (accumulator s) (accumulator s) := fx.1
    unfold squaredValue
    rw [rsp]
    refine (field_eq_cells _ sq _ (fun _ => ?_)).trans sqValue
    rw [show (probed s).mem = sq.mem from probe.memory]

theorem Working.local_area {base : Addr} {c : Invocation base} {s : CPU} (w : Working c s) :
    ByteArea s (s.reg 2#5) 96 := by
  rw [w.stack, localStack_from_bottom]
  exact w.scratch.slice 64 96 (by decide) (by decide) (by decide)

structure JoinedFacts {base : Addr} (c : Invocation base) (i : Fin 255) (s t : CPU) : Prop where
  pc : t.pc = base + 132#64
  count : t.reg 9#5 = BitVec.ofNat 64 i.val
  work : Working c t
  value : accumulator t =
    let q := Crypto.Ed25519.FeMul.reference (accumulator s) (accumulator s)
    if (exponentValue c.cpu).testBit i.val then Crypto.Ed25519.FeMul.reference q (initialValue s) else q
  kept : ∀ p, RoundPreserved s p → t.mem.cells p = s.mem.cells p

attribute [local irreducible] probed copiedSquare

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2300000 in
theorem join_round {base : Addr} {c : Invocation base} {i : Fin 255} {s : CPU} (start : RoundStart c i s) :
    BorrowedSailTrace (scope base c.cpu).protected s (joinedEvents (exponentValue c.cpu) i s) (joined s) ∧
      JoinedFacts c i s (joined s) := by
  let q := probed s
  obtain ⟨front, probe⟩ := square_probe start
  have sameSP : q.reg 2#5 = s.reg 2#5 := probe.work.stack.trans start.working.stack.symm
  cases route : (exponentValue c.cpu).testBit i.val with
  | false =>
    have arrived : q.pc = base + 116#64 := by simpa only [route, Bool.false_eq_true, if_false] using probe.pc
    have copy := square_copy_trace probe.work.wrapper arrived c.even probe.work.local_area probe.work.scopeRights
    have effect := square_copy_value q
    have stack : (copiedSquare q).reg 2#5 = q.reg 2#5 := effect.preserved _ (by decide)
    have which : joined s = copiedSquare q := by
      simp only [joined, probe.decision, route, Bool.false_eq_true, if_false, q]
    rw [which]
    refine ⟨by simpa only [joinedEvents, route, Bool.false_eq_true, if_false] using front.append copy,
      ⟨?_, (effect.preserved _ (by decide)).trans probe.counter,
        probe.work.propagate copy stack (effect.preserved _ (by decide)) (effect.preserved _ (by decide)), ?_, ?_⟩⟩
    · rw [effect.pc, arrived, BitVec.add_assoc]
      rfl
    · simp only [route, Bool.false_eq_true, if_false]
      unfold accumulator
      rw [stack, square_copy_field]
      change squaredValue (probed s) = _
      exact probe.value
    · intro x outside
      refine Eq.trans ?_ (probe.kept x outside)
      rw [effect.memory]
      exact writeWords_outside _ _ _ _ _ (by change 32 ≤ (x - (q.reg 2#5 + 32#64)).toNat; rw [sameSP]; exact outside.acc)
  | true =>
    have arrive : q.pc = base + 104#64 := by simpa only [route, if_true] using probe.pc
    have site : ChildSite c false q :=
      ⟨arrive, probe.work.stack, probe.work.wrapper, probe.work.child, probe.work.scratch⟩
    let prod := mulOutput false q
    have product := site.trace probe.work.scopeRights
    have result := mulOutput_exact false q
    have carried := child_carries false q
    have intermediate := probe.work.propagate product result.2.2.1 carried.1 carried.2.2
    have jump := join_trace intermediate.wrapper site.out_pc c.even intermediate.scopeRights
    have picked : joined s = productJoin prod := by
      rw [joined, probe.decision, route]
      rfl
    rw [picked]
    refine ⟨by simpa only [joinedEvents, route, if_true] using front.append (product.append jump),
      ⟨?_, carried.2.1.trans probe.counter, intermediate.propagate jump rfl rfl rfl, ?_, ?_⟩⟩
    · change prod.pc + 18#64 = _
      rw [show prod.pc = base + 114#64 from site.out_pc, BitVec.add_assoc]
      rfl
    · simp only [route, if_true]
      have effect : fieldAt prod (q.reg 2#5 + 32#64) =
          Crypto.Ed25519.FeMul.reference (squaredValue q) (fieldAt q (q.reg 2#5 + 0#64)) := result.1
      rw [BitVec.add_zero, ← show initialValue q = fieldAt q (q.reg 2#5) from rfl, probe.source, probe.value] at effect
      have stack : (productJoin prod).reg 2#5 = q.reg 2#5 := result.2.2.1
      unfold accumulator
      rw [stack]
      exact effect
    · intro x outside
      refine (mulOutput_frame false q x ?_ ?_).trans (probe.kept x outside)
      · rw [sameSP]
        exact outside.scratch
      · change 32 ≤ (x - (q.reg 2#5 + 32#64)).toNat
        rw [sameSP]
        exact outside.acc

set_option maxRecDepth 8192 in
theorem exponentAdvance_keeps (s : CPU) (r : Reg) (keep : r ≠ 9#5) :
    (exponentAdvance s).reg r = s.reg r := by
  let q := decremented s
  have fields : q.reg r = s.reg r := execute_keeps_register decrementCode s r (by
    simp only [decrementCode, List.all_cons, List.all_nil, Bool.and_true]
    apply decide_eq_true
    change some (9#5 : Reg) ≠ some r
    exact (fun h => keep (Option.some.inj h).symm))
  have registers : (branchOp.step q).regs = q.regs := by
    simp only [branchOp, Crypto.Ed25519.PublicKey.RISCV64.NativeOp.step,
      Crypto.X25519.Invert.RISCV64.Op.step, Crypto.AES128CTR.RISCV64.Op.step]
    by_cases nonnegative : 0 ≤ (q.reg 9#5).toInt
    · rw [if_pos nonnegative]
    · rw [if_neg nonnegative]
      rfl
  change (branchOp.step q).reg r = _
  have same := congrArg (fun regs => ({q with regs} : CPU).reg r) registers
  exact same.trans fields

structure RoundFacts {base : Addr} (c : Invocation base) (i : Fin 255) (s t : CPU) : Prop where
  pc : t.pc = base + (if 0 < i.val then 70#64 else 138#64)
  count : t.reg 9#5 = BitVec.ofNat 64 i.val - 1#64
  work : Working c t
  value : accumulator t =
    let q := Crypto.Ed25519.FeMul.reference (accumulator s) (accumulator s)
    if (exponentValue c.cpu).testBit i.val then Crypto.Ed25519.FeMul.reference q (initialValue s) else q
  input : initialValue t = initialValue s
  kept : ∀ p, RoundPreserved s p → t.mem.cells p = s.mem.cells p

attribute [local irreducible] joined

theorem execute_round {base : Addr} {c : Invocation base} {i : Fin 255} {s : CPU} (start : RoundStart c i s) :
    BorrowedSailTrace (scope base c.cpu).protected s (roundEvents (exponentValue c.cpu) i s) (advanced s) ∧
      RoundFacts c i s (advanced s) := by
  obtain ⟨head, facts⟩ := join_round start
  let j := joined s
  have tail := latch_trace facts.work.wrapper facts.pc c.even facts.work.scopeRights
  obtain ⟨pc, counter, mem, sp⟩ := exponentAdvance_effect j i facts.count
  have work := facts.work.propagate tail sp (exponentAdvance_keeps j _ (by decide))
    (exponentAdvance_keeps j _ (by decide))
  have memory : (advanced s).mem = j.mem := mem
  have keep (p : Addr) (outside : RoundPreserved s p) : (advanced s).mem.cells p = s.mem.cells p := by
    rw [memory]
    exact facts.kept p outside
  refine ⟨head.append tail, ⟨?_, counter, work, ?_, ?_, keep⟩⟩
  · change (exponentAdvance j).pc = _
    rw [pc, facts.pc, BitVec.add_assoc]
    by_cases next : 0 < i.val <;> simp only [next, if_true, if_false] <;> rfl
  · have rsp : (advanced s).reg 2#5 = j.reg 2#5 := sp
    unfold accumulator
    rw [rsp]
    exact (field_eq_cells _ j _ (fun _ => by rw [memory])).trans facts.value
  · have rsp : (advanced s).reg 2#5 = s.reg 2#5 := work.stack.trans start.working.stack.symm
    unfold initialValue
    rw [rsp]
    exact field_eq_cells _ _ _ (fun p => keep _ (scalar_preserves_original s p))

end Crypto.Ed25519.FePow.RISCV64
