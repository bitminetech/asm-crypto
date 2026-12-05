import Proofs.BlsFpPow.ARMCall
import Proofs.BlsFpMul.ARMReplay

namespace Crypto.BlsFpPow.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.AES128CTR.ARM64 (PublicRegisters call_observation_public)
open Crypto.BlsFpMul.ARM64 (Operands publicArgs public_trace)

structure ProductPublic (s t : State) : Prop where
  stack : s.sp = t.sp
  destination : s.readReg64 .x0 = t.readReg64 .x0
  first : s.readReg64 .x1 = t.readReg64 .x1
  second : s.readReg64 .x2 = t.readReg64 .x2

theorem ProductPublic.for_slots {base : Word} {c d : Invocation base} {s t : State} {dst lhs rhs : Slot}
    (left : SlotOperation c s dst lhs rhs) (right : SlotOperation d t dst lhs rhs)
    (stack : c.cpu.sp = d.cpu.sp) : ProductPublic s t := by
  have sameSlot (i : Slot) : (slot c.cpu i).base = (slot d.cpu i).base := by
    rw [slot_base, slot_base]
    exact congrArg (fun sp : Word => sp - 912#64 + BitVec.ofNat 64 (48 * i.val)) stack
  exact ⟨left.memory.stack.trans ((congrArg (fun sp : Word => sp - 912#64) stack).trans right.memory.stack.symm),
    left.destination.trans ((sameSlot dst).trans right.destination.symm),
    left.first.trans ((sameSlot lhs).trans right.first.symm),
    left.second.trans ((sameSlot rhs).trans right.second.symm)⟩

theorem MulSite.entry_public (site : MulSite) {base : Word} {s t : State}
    (pcS : s.pc = base + BitVec.ofNat 64 site.offset)
    (pcT : t.pc = base + BitVec.ofNat 64 site.offset) (shared : ProductPublic s t) :
    PublicRegisters (publicArgs .entry) (site.entry s) (site.entry t) := by
  have first := site.target pcS
  have second := site.target pcT
  have samePC := pcS.trans pcT.symm
  refine ⟨first.1.trans second.1.symm, first.2.2.2.1.trans (shared.stack.trans second.2.2.2.1.symm), ?_⟩
  intro r member
  change r ∈ [0#5, 1#5, 2#5, 30#5] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact (site.keeps_register s .x0 (by decide)).trans (shared.destination.trans (site.keeps_register t .x0 (by decide)).symm)
  · exact (site.keeps_register s .x1 (by decide)).trans (shared.first.trans (site.keeps_register t .x1 (by decide)).symm)
  · exact (site.keeps_register s .x2 (by decide)).trans (shared.second.trans (site.keeps_register t .x2 (by decide)).symm)
  · exact first.2.1.trans ((congrArg (· + 4#64) samePC).trans second.2.1.symm)

set_option maxRecDepth 16000 in
theorem MulSite.paired (site : MulSite) {base : Word} {s t : State}
    (pcS : s.pc = base + BitVec.ofNat 64 site.offset) (pcT : t.pc = base + BitVec.ofNat 64 site.offset)
    (codeS : (imageAt base .wrapper).CodeLoaded s.mem) (codeT : (imageAt base .wrapper).CodeLoaded t.mem)
    (mulS : (imageAt base .product).CodeLoaded s.mem) (mulT : (imageAt base .product).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (argsS : Operands (site.entry s)) (argsT : Operands (site.entry t)) (shared : ProductPublic s t) :
    ∃ events, events.length = 452 ∧ LinkedExecution (imageAt base) s events (site.result s) ∧
      LinkedExecution (imageAt base) t events (site.result t) := by
  obtain ⟨_, eventsS, _, bodyS, pathS⟩ := site.product_path pcS codeS mulS liveS argsS
  obtain ⟨_, eventsT, _, bodyT, pathT⟩ := site.product_path pcT codeT mulT liveT argsT
  have edge := call_observation_public site.delta (pcS.trans pcT.symm) shared.stack
  have body := public_trace bodyS bodyT (site.entry_public pcS pcT shared)
  have count : Crypto.BlsFpMul.ARM64.code.length = 451 := by decide +kernel
  have extent : (instructionObservation site.instruction s :: eventsS).length = 452 := by
    simp only [List.length_cons, bodyS.event_count, count]
  refine ⟨_, extent, pathS, ?_⟩
  rw [MulSite.instruction, edge, body]
  exact pathT

end Crypto.BlsFpPow.ARM64
