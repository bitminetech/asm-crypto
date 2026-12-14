import Proofs.Ed25519ScalarMul.X86Trace
import Proofs.Secp256k1ModPow.X86CallPath

namespace Crypto.Secp256k1.ModPow.X86_64

open X86
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (move move_effect localAccesses)
open Crypto.X25519.Invert.X86_64 (selectLimb select_limb_effect shiftByCL shift_data testLowBit test_data)
open Crypto.X25519.Mul.X86_64 (publicEvents publicEvents_append)

private theorem prepare_events {s t : Cpu} (site : ProductSite) (a : s.ms = none) (b : t.ms = none)
    (pc : s.rip = t.rip) : publicEvents (prepare site.squares) s = publicEvents (prepare site.squares) t := by
  have lea_empty (u : Cpu) (d : GPR) : localAccesses u (leaAccumulator d) = some [] := rfl
  have sq_empty (u : Cpu) (d : GPR) : localAccesses u (leaSquare d) = some [] := rfl
  have move_empty (u : Cpu) (d r : GPR) : localAccesses u (move d r) = some [] := rfl
  cases site <;> simp (config := {decide := true}) only [ProductSite.squares, prepare, publicEvents, lea_effect,
    move_effect, square_lea, sq_empty, lea_empty, move_empty, Option.getD_some, Bool.false_eq_true, if_true, if_false, a, b, pc]

theorem ProductSite.public_trace {base : Val} {s t : Cpu} (site : ProductSite) (rights : RoundCode base)
    (aPC : s.rip = base + BitVec.ofNat 64 site.offset) (bPC : t.rip = base + BitVec.ofNat 64 site.offset)
    (aLive : s.ms = none) (bLive : t.ms = none) (aReady : RoundReady s) (bReady : RoundReady t)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (table : s.regs.get .r12 = t.regs.get .r12) :
    site.trace s = site.trace t := by
  have a := site.child_entry s base aLive aPC rights.multiply
  have b := site.child_entry t base bLive bPC rights.multiply
  have pc := aPC.trans bPC.symm
  have calls : (site.ready s).rip = (site.ready t).rip := by
    rw [(site.prepare_effect s aLive).pc, (site.prepare_effect t bLive).pc, pc]
  have same : Crypto.P256.ModMul.X86_64.PublicPointers
      (Crypto.Ed25519.ScalarMul.X86_64.reordered (site.callee s))
      (Crypto.Ed25519.ScalarMul.X86_64.reordered (site.callee t)) := by
    refine ⟨a.stack.trans ((congrArg (fun p => p - 8#64) stack).trans b.stack.symm), ?_, ?_, ?_,
      a.table.trans (table.trans b.table.symm)⟩
    · exact a.result.trans ((congrArg (fun p => p + site.dstOffset) stack).trans b.result.symm)
    · exact a.left.trans ((congrArg (fun p => p + site.leftOffset) stack).trans b.left.symm)
    · exact a.right.trans ((congrArg (fun p => p + site.rightOffset) stack).trans b.right.symm)
  rw [ProductSite.trace, ProductSite.trace, prepare_events site aLive bLive pc, calls, stack, Crypto.P256.ModMul.X86_64.observe,
    Crypto.Ed25519.ScalarMul.X86_64.reorderedPublic _ _ (a.bodyPC.trans b.bodyPC.symm) a.live b.live (a.inputs aReady) (b.inputs bReady) same]

private def gateEvents (p address : Val) : List Event :=
  [(p, move .rax .r13, []), (p + 3#64, selectLimb, []), (p + 7#64, exponentLoad, [⟨false, address, 8⟩]),
   (p + 12#64, countMove, []), (p + 15#64, shiftByCL, []), (p + 18#64, testLowBit, []), (p + 20#64, skip, [])]

set_option maxHeartbeats 3300000 in
set_option maxRecDepth 11000 in
private theorem gate_events (s : Cpu) (i : Fin 256) (live : s.ms = none)
    (count : s.regs.get .r13 = BitVec.ofNat 64 i.val) :
    publicEvents examineBit s = gateEvents s.rip (exponentAddress s i) := by
  let moved := step (move .rax .r13) s
  let selected := step selectLimb moved
  let loaded := step exponentLoad selected
  let input := execute exponentPrefix s
  let shifted := step shiftByCL input
  let tested := step testLowBit shifted
  have moveEq := move_effect s .rax .r13 live
  have movePC : moved.rip = s.rip + 3#64 := congrArg Cpu.rip moveEq
  have moveLive : moved.ms = none := (congrArg Cpu.ms moveEq).trans live
  obtain ⟨_, selectPC, _, _, selectLive⟩ := select_limb_effect moved moveLive
  have atSelect : selected.rip = s.rip + 7#64 := by
    rw [show selected.rip = _ from selectPC, movePC, BitVec.add_assoc]
    rfl
  have atLoad : loaded.rip = s.rip + 12#64 := by
    have h : loaded.rip = selected.rip + 5#64 := congrArg Cpu.rip (load_effect selected selectLive)
    rw [h, atSelect, BitVec.add_assoc]
    rfl
  have lookup := exponent_access i live count
  have inReady := exponent_prefix s i live count
  obtain ⟨_, shiftPC, alive, _⟩ := shift_data input inReady.live
  have atShift : shifted.rip = s.rip + 18#64 := by
    rw [show shifted.rip = _ from shiftPC, inReady.pc, BitVec.add_assoc]
    rfl
  obtain ⟨_, testPC, _, _⟩ := test_data shifted alive
  have atTest : tested.rip = s.rip + 20#64 := by
    rw [show tested.rip = _ from testPC, atShift, BitVec.add_assoc]
    rfl
  rw [prefix_shape, publicEvents_append]
  change (s.rip, move .rax .r13, []) :: (moved.rip, selectLimb, []) ::
      (selected.rip, exponentLoad, (localAccesses selected exponentLoad).getD []) ::
      (loaded.rip, countMove, []) :: [] ++
      [(input.rip, shiftByCL, []), (shifted.rip, testLowBit, []), (tested.rip, skip, [])] = _
  rw [movePC, atSelect, atLoad, inReady.pc, atShift, atTest, lookup]
  rfl

private theorem latch_public {s t : Cpu} (a : s.ms = none) (b : t.ms = none) (pc : s.rip = t.rip) :
    publicEvents latch s = publicEvents latch t := by
  change [(s.rip, decrement, []), ((step decrement s).rip, continueRound, [])] =
    [(t.rip, decrement, []), ((step decrement t).rip, continueRound, [])]
  rw [decrement_effect s a, decrement_effect t b]
  simp only [pc]

structure PublicLoop (s t : Cpu) : Prop where
  pc : s.rip = t.rip
  stack : s.regs.get .rsp = t.regs.get .rsp
  destination : s.regs.get .rbx = t.regs.get .rbx
  expPointer : s.regs.get .rbp = t.regs.get .rbp
  table : s.regs.get .r12 = t.regs.get .r12
  exponent : exponentValue s = exponentValue t

theorem PublicLoop.through {s t u v : Cpu} (same : PublicLoop s t)
    (a : LoopRegisters s u) (b : LoopRegisters t v)
    (pc : u.rip = v.rip) (bits : exponentValue u = exponentValue s) (bits' : exponentValue v = exponentValue t) :
    PublicLoop u v :=
  ⟨pc, a.stack.trans (same.stack.trans b.stack.symm), a.outptr.trans (same.destination.trans b.outptr.symm),
    a.expPtr.trans (same.expPointer.trans b.expPtr.symm), a.tablePtr.trans (same.table.trans b.tablePtr.symm),
    bits.trans (same.exponent.trans bits'.symm)⟩

attribute [local irreducible] ProductSite.out savedSquare gate in
set_option maxHeartbeats 5200000 in
set_option maxRecDepth 14000 in
theorem products_public {base : Val} {s t : Cpu} (rights : RoundCode base) (same : PublicLoop s t) (i : Fin 256)
    (pc : s.rip = base + 103#64) (aLive : s.ms = none) (bLive : t.ms = none)
    (aCount : s.regs.get .r13 = BitVec.ofNat 64 i.val) (bCount : t.regs.get .r13 = BitVec.ofNat 64 i.val)
    (aReady : RoundReady s) (bReady : RoundReady t) :
    productTrace s = productTrace t := by
  let sa := savedSquare (ProductSite.square.out s)
  let sb := savedSquare (ProductSite.square.out t)
  have pc' := same.pc.symm.trans pc
  have a := ProductSite.square.product_effect (ProductSite.square.child_entry s base aLive pc rights.multiply) aReady
    (rights.return_site .square pc)
  have b := ProductSite.square.product_effect (ProductSite.square.child_entry t base bLive pc' rights.multiply) bReady
    (rights.return_site .square pc')
  have sqEvents := ProductSite.square.public_trace rights pc pc' aLive bLive aReady bReady same.stack same.table
  have innerPC := a.pc.trans ((congrArg (fun p => p + BitVec.ofNat 64 (ProductSite.square.prepSize + 5)) same.pc).trans b.pc.symm)
  have innerStack := a.stack.trans (same.stack.trans b.stack.symm)
  have copy : publicEvents saveSquare (ProductSite.square.out s) = publicEvents saveSquare (ProductSite.square.out t) :=
    copy_public .rsp .rsp 64 32 _ _ 4 a.live b.live (by decide) (by decide) innerPC innerStack innerStack
  have a := a.completed aReady
  have b := b.completed bReady
  have square := same.through a.loop_registers b.loop_registers
    (a.pc.trans ((congrArg (fun p => p + 63#64) same.pc).trans b.pc.symm))
    a.inputs.exponent b.inputs.exponent
  have ac := a.loop_registers.index.trans aCount
  have bc := b.loop_registers.index.trans bCount
  have gateEventsEq : publicEvents examineBit sa = publicEvents examineBit sb := by
    rw [gate_events sa i a.live ac, gate_events sb i b.live bc, square.pc, exponentAddress, exponentAddress, square.expPointer]
  have bit : bitTaken sa = bitTaken sb := by
    rw [bit_taken_eq sa i ac, bit_taken_eq sb i bc, square.exponent]
  change (ProductSite.square.trace s ++ publicEvents saveSquare (ProductSite.square.out s) ++ publicEvents examineBit sa) ++
      (if bitTaken sa then ProductSite.multiply.trace (gate sa) else []) =
    (ProductSite.square.trace t ++ publicEvents saveSquare (ProductSite.square.out t) ++ publicEvents examineBit sb) ++
      (if bitTaken sb then ProductSite.multiply.trace (gate sb) else [])
  rw [sqEvents, copy, gateEventsEq, ← bit]
  by_cases yes : bitTaken sa = true
  · have test_spec (state : Cpu) (location : state.rip = base + 166#64) (live : state.ms = none)
        (counter : state.regs.get .r13 = BitVec.ofNat 64 i.val) (taken : bitTaken state = true) :
        GateEffect state (gate state) i ∧ (gate state).rip = base + BitVec.ofNat 64 ProductSite.multiply.offset := by
      have target : canonical (state.rip + 43#64) = true := by
        rw [location, BitVec.add_assoc]
        exact rights.wrapper 209 (by decide +kernel)
      have passed := gate_effect state i live counter target
      refine ⟨passed, ?_⟩
      rw [passed.pc, if_pos taken, location, BitVec.add_assoc]
      rfl
    have aPC : sa.rip = base + 166#64 := by rw [a.pc, pc, BitVec.add_assoc]; rfl
    have bPC := square.pc.symm.trans aPC
    obtain ⟨pa, ma⟩ := test_spec sa aPC a.live ac yes
    obtain ⟨pb, mb⟩ := test_spec sb bPC b.live bc (bit.symm.trans yes)
    have ar := pa.kept.same_ready pa.memory a.ready
    have br := pb.kept.same_ready pb.memory b.ready
    rw [if_pos yes, if_pos yes, ProductSite.multiply.public_trace rights ma mb pa.live pb.live ar br
      (pa.kept.stack.trans (square.stack.trans pb.kept.stack.symm))
      (pa.kept.tablePtr.trans (square.table.trans pb.kept.tablePtr.symm))]
  · rw [if_neg yes, if_neg yes]

theorem cycle_public {base : Val} {s t : Cpu} (rights : RoundCode base) (same : PublicLoop s t) (i : Fin 256)
    (pc : s.rip = base + 103#64) (aLive : s.ms = none) (bLive : t.ms = none)
    (aCount : s.regs.get .r13 = BitVec.ofNat 64 i.val) (bCount : t.regs.get .r13 = BitVec.ofNat 64 i.val)
    (aReady : RoundReady s) (bReady : RoundReady t) :
    cycleTrace s = cycleTrace t ∧ PublicLoop (cycle s) (cycle t) := by
  have pc' := same.pc.symm.trans pc
  have a := (products_effect rights s i pc aLive aCount aReady).1
  have b := (products_effect rights t i pc' bLive bCount bReady).1
  have trace := products_public rights same i pc aLive bLive aCount bCount aReady bReady
  have atLatch : (products s).rip = (products t).rip := by rw [a.pc, b.pc, same.pc]
  have aCycle := cycle_effect rights s i pc aLive aCount aReady
  have bCycle := cycle_effect rights t i pc' bLive bCount bReady
  refine ⟨congrArg₂ List.append trace (latch_public a.live b.live atLatch), ?_⟩
  exact ⟨by rw [aCycle.pc, bCycle.pc, same.pc],
    aCycle.stack.trans (same.stack.trans bCycle.stack.symm),
    aCycle.output.trans (same.destination.trans bCycle.output.symm),
    aCycle.exponent.trans (same.expPointer.trans bCycle.exponent.symm),
    aCycle.table.trans (same.table.trans bCycle.table.symm),
    aCycle.bits.trans (same.exponent.trans bCycle.bits.symm)⟩

attribute [local irreducible] cycle cycleTrace in
theorem loop_public {base : Val} (rights : RoundCode base) (n : Nat) (s t : Cpu) (fits : n ≤ 256)
    (same : PublicLoop s t) (pc : 0 < n → s.rip = base + 103#64)
    (aLive : s.ms = none) (bLive : t.ms = none)
    (aCount : 0 < n → s.regs.get .r13 = BitVec.ofNat 64 (n - 1))
    (bCount : 0 < n → t.regs.get .r13 = BitVec.ofNat 64 (n - 1))
    (aReady : RoundReady s) (bReady : RoundReady t) : loopTrace n s = loopTrace n t := by
  induction n generalizing s t with
  | zero => rfl
  | succ n ih =>
    let i : Fin 256 := ⟨n, by omega⟩
    have top := pc (Nat.succ_pos n)
    have aIdx := aCount (Nat.succ_pos n)
    have bIdx := bCount (Nat.succ_pos n)
    have a := cycle_effect rights s i top aLive aIdx aReady
    have b := cycle_effect rights t i (same.pc.symm.trans top) bLive bIdx bReady
    obtain ⟨front, stable⟩ := cycle_public rights same i top aLive bLive aIdx bIdx aReady bReady
    have nextPC (more : 0 < n) : (cycle s).rip = base + 103#64 := by rw [a.pc, if_pos more]; exact top
    have nextA (more : 0 < n) : (cycle s).regs.get .r13 = BitVec.ofNat 64 (n - 1) := a.index.trans (Crypto.P256.ModPow.next_index n more)
    have nextB (more : 0 < n) : (cycle t).regs.get .r13 = BitVec.ofNat 64 (n - 1) := b.index.trans (Crypto.P256.ModPow.next_index n more)
    exact congrArg₂ List.append front (ih (cycle s) (cycle t) (by omega) stable nextPC a.live b.live nextA nextB a.ready b.ready)

end Crypto.Secp256k1.ModPow.X86_64
