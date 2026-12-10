import Proofs.BlsFpPow.ARMStandardProductMemory
import Proofs.BlsFpMul.ARMStandardPublic

namespace Crypto.BlsFpPow.ARM64.Standard

open Arm64
open Crypto.Poly1305 (Word)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (fragment_replay)
open Crypto.AES128CTR.ARM64 (PublicRegisters call_observation_public)
open Crypto.BlsFpMul.ARM64 (stagedCode staged_serial)
open Crypto.BlsFpMul.ARM64.StandardCall (image_decodes allowedCode stepCount)
open Crypto.BlsFpMul.ARM64.StandardTrace (publicArgs)

structure ProductPublic (s t : State) : Prop where
  stack : s.sp = t.sp
  first : s.readReg64 .x0 = t.readReg64 .x0
  second : s.readReg64 .x1 = t.readReg64 .x1
  destination : s.readReg64 .x2 = t.readReg64 .x2

theorem ProductPublic.for_slots {base : Word} {c d : Invocation base} {s t : State} {dst lhs rhs : Slot}
    (left : SlotOperation c s dst lhs rhs) (right : SlotOperation d t dst lhs rhs)
    (stack : c.cpu.sp = d.cpu.sp) : ProductPublic s t := by
  have sameSlot (i : Slot) : (slot c.cpu i).base = (slot d.cpu i).base := by
    rw [slot_base, slot_base]
    exact congrArg (fun sp : Word => sp - 912#64 + BitVec.ofNat 64 (48 * i.val)) stack
  exact ⟨left.memory.stack.trans ((congrArg (fun sp : Word => sp - 912#64) stack).trans right.memory.stack.symm),
    left.first.trans ((sameSlot lhs).trans right.first.symm),
    left.second.trans ((sameSlot rhs).trans right.second.symm),
    left.destination.trans ((sameSlot dst).trans right.destination.symm)⟩

theorem MulSite.entry_public (site : MulSite) {base : Word} {s t : State}
    (pcS : s.pc = base + BitVec.ofNat 64 site.offset)
    (pcT : t.pc = base + BitVec.ofNat 64 site.offset) (shared : ProductPublic s t) :
    PublicRegisters (publicArgs .entry) (execute site.instruction s) (execute site.instruction t) := by
  have first := site.target pcS
  have second := site.target pcT
  have samePC := pcS.trans pcT.symm
  refine ⟨first.1.trans second.1.symm, first.2.2.2.1.trans (shared.stack.trans second.2.2.2.1.symm), ?_⟩
  intro r member
  change r ∈ [0#5, 1#5, 2#5, 30#5] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact (site.keeps_register s .x0 (by decide)).trans (shared.first.trans (site.keeps_register t .x0 (by decide)).symm)
  · exact (site.keeps_register s .x1 (by decide)).trans (shared.second.trans (site.keeps_register t .x1 (by decide)).symm)
  · exact (site.keeps_register s .x2 (by decide)).trans (shared.destination.trans (site.keeps_register t .x2 (by decide)).symm)
  · exact first.2.1.trans ((congrArg (· + 4#64) samePC).trans second.2.1.symm)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem MulSite.paired (site : MulSite) {base : Word} {c d : Invocation base} {s t : State} {dst lhs rhs : Slot}
    (argsS : SlotOperation c s dst lhs rhs) (argsT : SlotOperation d t dst lhs rhs)
    (pcS : s.pc = base + BitVec.ofNat 64 site.offset) (pcT : t.pc = base + BitVec.ofNat 64 site.offset)
    (codeS : (imageAt base .wrapper).CodeLoaded s.mem) (codeT : (imageAt base .wrapper).CodeLoaded t.mem)
    (mulS : (imageAt base .product).CodeLoaded s.mem) (mulT : (imageAt base .product).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running) (shared : ProductPublic s t) :
    ∃ events, events.length = 457 ∧
      LinkedExecution (imageAt base) s events (runDecoded stagedCode (execute site.instruction s)) ∧
      LinkedExecution (imageAt base) t events (runDecoded stagedCode (execute site.instruction t)) := by
  let childS := execute site.instruction s
  let childT := execute site.instruction t
  have enterS := site.target pcS
  have enterT := site.target pcT
  have factsS := staged_serial childS (argsS.child c site pcS)
  have factsT := staged_serial childT (argsT.child d site pcT)
  have activeS : (runDecoded stagedCode childS).status = .Running := factsS.choose_spec.2.2.2.2.1.trans (enterS.2.2.2.2.trans liveS)
  have activeT : (runDecoded stagedCode childT).status = .Running := factsT.choose_spec.2.2.2.2.1.trans (enterT.2.2.2.2.trans liveT)
  have childPCs : childS.pc = productBase base + BitVec.ofNat 64 0 := by simpa using enterS.1
  have childPCt : childT.pc = productBase base + BitVec.ofNat 64 0 := by simpa using enterT.1
  have loadedS : (imageAt base .product).CodeLoaded childS.mem := by rw [enterS.2.2.1]; exact mulS
  have loadedT : (imageAt base .product).CodeLoaded childT.mem := by rw [enterT.2.2.1]; exact mulT
  obtain ⟨es, bodyS⟩ := fragment_replay image_decodes childPCs loadedS activeS
  obtain ⟨et, bodyT⟩ := fragment_replay image_decodes childPCt loadedT activeT
  have bodyEq := Crypto.BlsFpMul.ARM64.StandardPublic.public_trace bodyS bodyT (site.entry_public pcS pcT shared)
  have edge := call_observation_public site.delta (pcS.trans pcT.symm) shared.stack
  have count : (instructionObservation site.instruction s :: es).length = 457 := by
    simp only [List.length_cons, bodyS.event_count, stepCount]
  have pathS := (wrapper_call site pcS codeS liveS).append (replay_linked (routine := Image.product) bodyS allowedCode)
  have pathT := (wrapper_call site pcT codeT liveT).append (replay_linked (routine := Image.product) bodyT allowedCode)
  refine ⟨_, count, pathS, ?_⟩
  rw [MulSite.instruction, edge, bodyEq]
  exact pathT

end Crypto.BlsFpPow.ARM64.Standard
