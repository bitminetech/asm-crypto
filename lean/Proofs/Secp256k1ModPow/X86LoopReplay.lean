import Proofs.Secp256k1ModPow.X86CopyAccess

namespace Crypto.Secp256k1.ModPow.X86_64

open X86
open Crypto.Poly1305.X86_64 (DataGrants)
open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X25519.Mul.X86_64 (publicEvents)

def productTrace (s : Cpu) : List Event :=
  let square := savedSquare (ProductSite.square.out s)
  (ProductSite.square.trace s ++ publicEvents saveSquare (ProductSite.square.out s) ++ publicEvents examineBit square) ++
    (if bitTaken square then ProductSite.multiply.trace (gate square) else [])

def cycleTrace (s : Cpu) : List Event := productTrace s ++ publicEvents latch (products s)

structure ImagesLoaded (base : Val) (s : Cpu) : Prop where
  wrapper : loaded instructions base s
  multiplier : loaded Crypto.Ed25519.ScalarMulImage.X86_64.instructions (base + BitVec.ofNat 64 multiplierOffset) s

structure ImageRights (base : Val) (a : Authority) : Prop where
  wrapper : CodeAuthority instructions base a
  multiplier : CodeAuthority Crypto.Ed25519.ScalarMulImage.X86_64.instructions (base + BitVec.ofNat 64 multiplierOffset) a

theorem ImageRights.positions {base : Val} {a : Authority} (right : ImageRights base a) : RoundCode base := by
  refine ⟨fun off fit => (right.wrapper.code off fit).1, ?_⟩
  have first := right.multiplier.code 0 (by decide +kernel)
  simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using first.1

theorem ImagesLoaded.advance {base : Val} {a : Authority} {s t : Cpu} {events : List Event}
    (initial : ImagesLoaded base s) (g : ImageRights base a)
    (trace : LinkedReplay (familyAt base) a s events t) : ImagesLoaded base t :=
  ⟨trace.keeps_code g.wrapper initial.wrapper, trace.keeps_code g.multiplier initial.multiplier⟩

set_option maxRecDepth 22000 in
set_option maxHeartbeats 6200000 in
theorem products_replay {base : Val} {a : Authority} (rights : ImageRights base a) {s : Cpu} (i : Fin 256)
    (forms : ImagesLoaded base s) (pc : s.rip = base + 103#64) (awake : s.ms = none)
    (counter : s.regs.get .r13 = BitVec.ofNat 64 i.val) (ready : RoundReady s) (g : RoundAccess a s) :
    LinkedReplay (familyAt base) a s (productTrace s) (products s) := by
  let sq := savedSquare (ProductSite.square.out s)
  let tested := gate sq
  let vc := rights.positions
  have enters := ProductSite.square.child_entry s base awake pc vc.multiply
  have squared := ProductSite.square.product_effect enters ready (vc.return_site .square pc)
  have raw := ProductSite.square.linked vc pc awake ready forms.wrapper forms.multiplier rights.wrapper
    rights.multiplier (g.link_write ready.layout) (g.child ready.layout enters)
  have rawPC : (ProductSite.square.out s).rip = base + 126#64 := by
    rw [squared.pc, pc, BitVec.add_assoc]
    rfl
  have moved := squared.completed ready
  have r := g.registers squared.loop_registers
  have layout := squared.loop_registers.layout ready.layout
  have grants : DataGrants a saveSquare (ProductSite.square.out s) := by
    refine copy_grants _ _ _ _ _ _ _ _ squared.live (by decide) (by decide) ⟨?_,?_⟩
    · intro i hi
      have h := r.square_read layout (8 * i) 8 (by omega)
      rw [square_slot_base, BitVec.add_assoc, ← show BitVec.ofNat 64 64 = 64#64 from rfl, ← BitVec.ofNat_add] at h
      exact h
    · intro i hi
      have h := r.result_write layout (8 * i) 8 (by omega)
      rw [result_slot_base, BitVec.add_assoc, ← show BitVec.ofNat 64 32 = 32#64 from rfl, ← BitVec.ofNat_add] at h
      exact h
  have copy := fragment_replay copy_checked rawPC (forms.advance rights raw).wrapper rights.wrapper grants moved.live
  have square := raw.append copy
  have squared := moved
  have squareImage := forms.advance rights square
  have squareReady := squared.ready
  have squareRights := g.registers squared.loop_registers
  have sqPC : sq.rip = base + 166#64 := by
    rw [squared.pc, pc, BitVec.add_assoc]
    rfl
  have target : canonical (sq.rip + 43#64) = true := by
    rw [sqPC, BitVec.add_assoc]
    exact vc.wrapper 209 (by decide +kernel)
  have known := squared.loop_registers.index.trans counter
  have lookup := gate_effect sq i squared.live known target
  have gateWalk := fragment_replay gate_checked sqPC squareImage.wrapper rights.wrapper
    (gate_grants squareRights squareReady.layout i squared.live known) lookup.live
  have first := square.append gateWalk
  change LinkedReplay (familyAt base) a s
      ((ProductSite.square.trace s ++ publicEvents saveSquare (ProductSite.square.out s) ++ publicEvents examineBit sq) ++
        (if bitTaken sq then ProductSite.multiply.trace tested else []))
      (if bitTaken sq then ProductSite.multiply.out tested else tested)
  cases choice : bitTaken sq
  · simpa only [choice, Bool.false_eq_true, if_false, List.append_nil] using first
  · simp only [choice, if_true]
    have mulPC : tested.rip = base + BitVec.ofNat 64 ProductSite.multiply.offset := by
      rw [lookup.pc, choice, if_pos rfl, sqPC, BitVec.add_assoc]
      rfl
    have nextReady := lookup.kept.same_ready lookup.memory squareReady
    have g := squareRights.registers lookup.kept
    have imgs := forms.advance rights first
    have enters := ProductSite.multiply.child_entry tested base lookup.live mulPC vc.multiply
    have child := ProductSite.multiply.linked vc mulPC lookup.live nextReady imgs.wrapper imgs.multiplier
      rights.wrapper rights.multiplier (g.link_write nextReady.layout) (g.child nextReady.layout enters)
    exact first.append child

set_option maxRecDepth 17000 in
set_option maxHeartbeats 4200000 in
theorem cycle_replay {base : Val} {a : Authority} (rights : ImageRights base a) {s : Cpu} (i : Fin 256)
    (forms : ImagesLoaded base s) (pc : s.rip = base + 103#64) (awake : s.ms = none)
    (counter : s.regs.get .r13 = BitVec.ofNat 64 i.val) (ready : RoundReady s) (g : RoundAccess a s) :
    LinkedReplay (familyAt base) a s (cycleTrace s) (cycle s) := by
  have first := products_replay rights i forms pc awake counter ready g
  have before := (products_effect rights.positions s i pc awake counter ready).1
  have after := cycle_effect rights.positions s i pc awake counter ready
  have atLatch : (products s).rip = base + 209#64 := by
    rw [before.pc, pc, BitVec.add_assoc]
    rfl
  have exec := fragment_replay latch_checked atLatch (first.keeps_code rights.wrapper forms.wrapper) rights.wrapper
    (latch_grants a (products s)) after.live
  exact first.append exec

theorem CompletedCycle.access {a : Authority} {s t : Cpu} {i : Fin 256} (step : CompletedCycle s t i)
    (input : RoundAccess a s) : RoundAccess a t := by
  apply input.transport
  · simp only [workArea, step.stack]
  · simp only [constantTable, step.table]
  · simp only [publicExponent, step.exponent]

def loopTrace : Nat → Cpu → List Event
  | 0, _ => []
  | n + 1, s => cycleTrace s ++ loopTrace n (cycle s)

attribute [local irreducible] cycle cycleTrace

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4100000 in
theorem loop_replay {base : Val} {a : Authority} (rights : ImageRights base a) (n : Nat) (s : Cpu)
    (fits : n ≤ 256) (pc : 0 < n → s.rip = base + 103#64) (awake : s.ms = none)
    (counter : 0 < n → s.regs.get .r13 = BitVec.ofNat 64 (n - 1))
    (ready : RoundReady s) (g : RoundAccess a s) (forms : ImagesLoaded base s) :
    LinkedReplay (familyAt base) a s (loopTrace n s) (runRounds n s) := by
  induction n generalizing s with
  | zero => exact .nil _
  | succ n recur =>
    let i : Fin 256 := ⟨n, by omega⟩
    let next := cycle s
    have top := pc (Nat.succ_pos n)
    have index := counter (Nat.succ_pos n)
    have one : LinkedReplay (familyAt base) a s (cycleTrace s) next :=
      cycle_replay rights i forms top awake index ready g
    have step : CompletedCycle s next i := cycle_effect rights.positions s i top awake index ready
    have nextPC (more : 0 < n) : next.rip = base + 103#64 := by rw [step.pc, if_pos more]; exact top
    have nextIndex (more : 0 < n) : next.regs.get .r13 = BitVec.ofNat 64 (n - 1) :=
      step.index.trans (Crypto.P256.ModPow.next_index n more)
    have rest := recur next (by omega) nextPC step.live nextIndex step.ready (step.access g) (forms.advance rights one)
    exact one.append rest

end Crypto.Secp256k1.ModPow.X86_64
