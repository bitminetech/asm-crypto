import Proofs.KzgFft.ARMReturned

set_option autoImplicit false
namespace Crypto.Kzg.Fft.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

open Crypto.ARM64.Linked (replay_linked)

structure Agreement (s t : State) : Prop where
  stack : s.sp = t.sp
  left : s.readReg64 .x0 = t.readReg64 .x0
  right : s.readReg64 .x1 = t.readReg64 .x1
  dest : s.readReg64 .x2 = t.readReg64 .x2
  link : s.readReg64 .x30 = t.readReg64 .x30

namespace Add
open Crypto.Kzg.FrAdd.ARM64

def cost : Nat := code.length

theorem raw {l r : Address} (a : Invocation (addBase l)) (b : Invocation (addBase r))
    (base : l = r)
    (same : Agreement a.cpu b.cpu) :
    ∃ es : List (InstructionObservation), es.length = cost ∧
      LinkedExecution (imageAt l) a.cpu es (execute a.cpu) ∧
      LinkedExecution (imageAt r) b.cpu es (execute b.cpu) := by
  subst r
  obtain ⟨e,p⟩ := Crypto.Kzg.FrAdd.ARM64.Quotient.native_path a
  obtain ⟨g,q⟩ := Crypto.Kzg.FrAdd.ARM64.Quotient.native_path b
  have eq : e = g := by
    apply public_trace p q
    refine ⟨a.pc.trans b.pc.symm,same.stack,?_⟩
    intro i hit
    change i ∈ [0#5,1#5,2#5,30#5] at hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl | rfl | rfl | rfl
    · exact same.left
    · exact same.right
    · exact same.dest
    · exact same.link
  subst g
  exact ⟨_,p.event_count,replay_linked (imageAt := imageAt l) (routine := .add) p (Crypto.Poly1305.ARM64.checkStraightLine_permitted verified_code.2),
    replay_linked (imageAt := imageAt l) (routine := .add) q (Crypto.Poly1305.ARM64.checkStraightLine_permitted verified_code.2)⟩

end Add

namespace Sub
open Crypto.Kzg.FrSub.ARM64

def cost : Nat := code.length

theorem raw {l r : Address} (a : Invocation (subBase l)) (b : Invocation (subBase r))
    (base : l = r)
    (same : Agreement a.cpu b.cpu) :
    ∃ es : List (InstructionObservation), es.length = cost ∧
      LinkedExecution (imageAt l) a.cpu es (execute a.cpu) ∧
      LinkedExecution (imageAt r) b.cpu es (execute b.cpu) := by
  subst r
  obtain ⟨e,p⟩ := Crypto.Kzg.FrSub.ARM64.Quotient.native_path a
  obtain ⟨g,q⟩ := Crypto.Kzg.FrSub.ARM64.Quotient.native_path b
  have eq : e = g := by
    apply public_trace p q
    refine ⟨a.pc.trans b.pc.symm,same.stack,?_⟩
    intro i hit
    change i ∈ [0#5,1#5,2#5,30#5] at hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl | rfl | rfl | rfl
    · exact same.left
    · exact same.right
    · exact same.dest
    · exact same.link
  subst g
  exact ⟨_,p.event_count,replay_linked (imageAt := imageAt l) (routine := .sub) p (Crypto.Poly1305.ARM64.checkStraightLine_permitted verified_code.2),
    replay_linked (imageAt := imageAt l) (routine := .sub) q (Crypto.Poly1305.ARM64.checkStraightLine_permitted verified_code.2)⟩

end Sub

namespace Multiply
open Crypto.Kzg.FrMul.ARM64

open Crypto.Poly1305.ARM64 (Replay checkStraightLine_permitted)
open Crypto.AES128CTR.ARM64 (PublicRegisters)
open Crypto.Kzg.BatchInverse.ARM64.Multiply (native)
theorem embed {base : Address} {s t : Arm64.State} {es : List InstructionObservation}
    (path : Replay (Crypto.Kzg.FrMul.ARM64.program (mulBase base)) s code es t) :
    LinkedExecution (imageAt base) s es t := by
  exact replay_linked (imageAt := imageAt base) (routine := .mul) path
    (checkStraightLine_permitted verified_code.2)

theorem paired {base : Address} (a b : Invocation (mulBase base))
    (stack : a.cpu.sp = b.cpu.sp)
    (left : a.cpu.readReg64 .x0 = b.cpu.readReg64 .x0)
    (right : a.cpu.readReg64 .x1 = b.cpu.readReg64 .x1)
    (dst : a.cpu.readReg64 .x2 = b.cpu.readReg64 .x2)
    (lr : a.cpu.readReg64 .x30 = b.cpu.readReg64 .x30) :
    ∃ es : List InstructionObservation, es.length = 219 ∧ LinkedExecution (imageAt base) a.cpu es (execute a.cpu) ∧
      LinkedExecution (imageAt base) b.cpu es (execute b.cpu) := by
  have same : PublicRegisters (publicArgs false) a.cpu b.cpu := by
    refine ⟨a.pc.trans b.pc.symm,stack,?_⟩
    intro r hit
    change r ∈ [0#5,1#5,2#5,30#5] at hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl | rfl | rfl | rfl
    · exact left
    · exact right
    · exact dst
    · exact lr
  obtain ⟨es,pa⟩ := native a
  obtain ⟨other,pb⟩ := native b
  obtain rfl := public_trace pa pb same
  exact ⟨_,pa.event_count.trans verified_code.1,embed pa,embed pb⟩

def cost : Nat := 219

theorem raw {l r : Address} (a : Invocation (mulBase l)) (b : Invocation (mulBase r))
    (base : l = r)
    (same : Agreement a.cpu b.cpu) :
    ∃ es : List (InstructionObservation), es.length = cost ∧
      LinkedExecution (imageAt l) a.cpu es (execute a.cpu) ∧
      LinkedExecution (imageAt r) b.cpu es (execute b.cpu) := by
  subst r
  exact paired a b same.stack same.left same.right same.dest same.link

end Multiply

end Crypto.Kzg.Fft.ARM64
