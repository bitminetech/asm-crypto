import Proofs.P256PointAffine.ARMThroughPower
import Proofs.P256ModMul.ARMTrace

namespace Crypto.P256.PointAffine.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded instructionObservation)
open Crypto.AES128CTR.ARM64 (PublicRegisters needsFlags call_observation_public)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.P256.ModPow.ARM64 (fixedRegisters paired_flow checkedFlow operations)
open Crypto.P256.PointLoad.ARM64 (fieldCode fieldRun)
open Crypto.Poly1305.ARM64 (fragment_replay)

set_option maxHeartbeats 7500000
set_option maxRecDepth 20000

structure SameWork (s t : State) : Prop where
  pc : s.pc = t.pc
  stack : s.sp = t.sp
  input : s.readReg64 .x20 = t.readReg64 .x20
  output : s.readReg64 .x19 = t.readReg64 .x19
  pool : s.readReg64 .x28 = t.readReg64 .x28

theorem SameWork.address {s t : State} (h : SameWork s t) (op : Operand) :
    slotAddress s op = slotAddress t op := by cases op <;> simp only [slotAddress, h.stack, h.input, h.output]

theorem SameWork.after {s t u v : State} (h : SameWork s t) (a : FrameRegisters s u)
    (b : FrameRegisters t v) (pc : u.pc = v.pc) : SameWork u v :=
  ⟨pc, a.stack.trans (h.stack.trans b.stack.symm), a.input.trans (h.input.trans b.input.symm),
    a.output.trans (h.output.trans b.output.symm), a.modulus.trans (h.pool.trans b.modulus.symm)⟩

private def parentRegs : List (BitVec 5) := [19, 20, 28]

private theorem arguments_public {s t : State} (same : SameWork s t) (i : ProductIndex)
    (liveS : s.status = .Running) (liveT : t.status = .Running) :
    decodedEvents (arguments (product i)) s = decodedEvents (arguments (product i)) t := by
  have regs : PublicRegisters parentRegs s t := by
    refine ⟨same.pc, same.stack, ?_⟩
    intro reg member
    simp only [parentRegs, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact same.output
    · exact same.input
    · exact same.pool
  have opts : ∀ j : ProductIndex,
      let flow := fixedRegisters parentRegs (arguments (product j))
      checkedFlow parentRegs flow = true ∧ needsFlags (operations flow) = false := by decide +kernel
  let flow := fixedRegisters parentRegs (arguments (product i))
  have ops : operations flow = arguments (product i) := by
    rw [show flow = fixedRegisters parentRegs (arguments (product i)) from rfl, operations, fixedRegisters, List.map_map]
    exact List.map_id _
  have known := opts i
  have rs : (runDecoded (operations flow) s).status = .Running := by
    rw [ops]; exact (prepare_product i s).live.trans liveS
  have rt : (runDecoded (operations flow) t).status = .Running := by
    rw [ops]; exact (prepare_product i t).live.trans liveT
  have data := (paired_flow flow regs (fun flags => by rw [known.2] at flags; contradiction) known.1 rs rt).1
  rwa [ops] at data

private theorem nested_public {base : BitVec 64} {i : ProductIndex} {s t : State} (same : SameWork s t)
    (a : ProductEntry base i s (enteredProduct i s)) (b : ProductEntry base i t (enteredProduct i t)) :
    PublicRegisters Crypto.P256.ModMul.ARM64.publicArgs (enteredProduct i s) (enteredProduct i t) := by
  refine ⟨a.pc.trans b.pc.symm, a.frame.stack.trans (same.stack.trans b.frame.stack.symm), ?_⟩
  intro r member
  simp only [Crypto.P256.ModMul.ARM64.publicArgs, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact a.output.trans ((same.address _).trans b.output.symm)
  · exact a.left.trans ((same.address _).trans b.left.symm)
  · exact a.right.trans ((same.address _).trans b.right.symm)
  · exact a.modulus.trans (same.pool.trans b.modulus.symm)
  · exact a.link.trans b.link.symm

theorem product_trace_public {base : BitVec 64} {s t : State} (same : SameWork s t) (i : ProductIndex)
    (pc : s.pc = base + BitVec.ofNat 64 (argumentOffset i)) (left : Resources base s) (right : Resources base t)
    (runS : (productRun i s).status = .Running) (runT : (productRun i t).status = .Running) :
    productEvents i s = productEvents i t := by
  have a : Prepared (product i) s (argumentsRun i s) := prepare_product i s
  have b : Prepared (product i) t (argumentsRun i t) := prepare_product i t
  have branch := call_observation_public (BitVec.ofNat 64 (multiplyOffset - callOffset i))
    (a.pc.trans ((congrArg (fun pc => pc + 16#64) same.pc).trans b.pc.symm))
    (a.frame.stack.trans (same.stack.trans b.frame.stack.symm))
  have entryS := product_entry i s pc
  have entryT := product_entry i t (same.pc.symm.trans pc)
  have codeS : (Crypto.P256.ModMul.ARM64.program (multiplyBase base)).CodeLoaded (enteredProduct i s).mem := by
    rw [entryS.memory, ← linked_multiplier]; exact left.loaded _
  have codeT : (Crypto.P256.ModMul.ARM64.program (multiplyBase base)).CodeLoaded (enteredProduct i t).mem := by
    rw [entryT.memory, ← linked_multiplier]; exact right.loaded _
  obtain ⟨eventsS, pathS⟩ := fragment_replay Crypto.P256.ModMul.ARM64.verified_code.2
    (by simpa using entryS.pc) codeS runS
  obtain ⟨eventsT, pathT⟩ := fragment_replay Crypto.P256.ModMul.ARM64.verified_code.2
    (by simpa using entryT.pc) codeT runT
  have child := Crypto.P256.ModMul.ARM64.public_trace pathS pathT (nested_public same entryS entryT)
  rw [pathS.decoded_events, pathT.decoded_events] at child
  change decodedEvents (fieldCode .mul) (enteredProduct i s) =
    decodedEvents (fieldCode .mul) (enteredProduct i t) at child
  unfold productEvents
  rw [arguments_public same i left.live right.live, child]
  exact congrArg (fun event => (decodedEvents (arguments (product i)) t ++ [event]) ++
    decodedEvents (fieldCode .mul) (enteredProduct i t)) branch

attribute [local irreducible] productRun in
theorem products_trace_public {base : BitVec 64} {s t : State} (same : SameWork s t)
    (pc : s.pc = base + 80#64) (a : ProductControls base s) (b : ProductControls base t) :
    allProductEvents s = allProductEvents t := by
  have public1 := same.after a.frame1 b.frame1 (a.pc1.trans b.pc1.symm)
  have public2 := same.after a.frame2 b.frame2 (a.pc2.trans b.pc2.symm)
  have public3 := same.after a.frame3 b.frame3 (a.pc3.trans b.pc3.symm)
  have trace0 := product_trace_public same 0 pc a.s0 b.s0 a.s1.live b.s1.live
  have trace1 := product_trace_public public1 1 a.pc1 a.s1 b.s1 a.s2.live b.s2.live
  have trace2 := product_trace_public public2 2 a.pc2 a.s2 b.s2 a.s3.live b.s3.live
  have trace3 := product_trace_public public3 3 a.pc3 a.s3 b.s3 a.live4 b.live4
  simp only [allProductEvents, trace0, trace1, trace2, trace3]

end Crypto.P256.PointAffine.ARM64
