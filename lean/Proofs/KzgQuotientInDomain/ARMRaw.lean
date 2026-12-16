import Proofs.KzgQuotientInDomain.ARMReturned

set_option autoImplicit false
namespace Crypto.Kzg.QuotientInDomain.ARM64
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

def cost : Nat := 219

theorem raw {l r : Address} (a : Invocation (mulBase l)) (b : Invocation (mulBase r))
    (base : l = r)
    (same : Agreement a.cpu b.cpu) :
    ∃ es : List (InstructionObservation), es.length = cost ∧
      LinkedExecution (imageAt l) a.cpu es (execute a.cpu) ∧
      LinkedExecution (imageAt r) b.cpu es (execute b.cpu) := by
  subst r
  revert same
  revert a b
  rw [← mul_base]
  intro a b same
  obtain ⟨es,len,p,q⟩ := BatchInverse.ARM64.Multiply.paired
    (base := batchBase l) a b same.stack same.left same.right same.dest same.link
  exact ⟨_,len,embed_batch p,embed_batch q⟩

end Multiply

end Crypto.Kzg.QuotientInDomain.ARM64
