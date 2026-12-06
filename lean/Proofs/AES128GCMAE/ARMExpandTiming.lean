import Proofs.AES128GCMAE.ARMSchedule

namespace Crypto.AES128GCMAE.ARM64

open Arm64
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.AES128CTR.ARM64 (PublicRegisters expand_call_public_trace)

theorem workspace_public {base : Addr} {a b : Invocation base} (same : SamePublic a b) :
    workspaceBase a.cpu = workspaceBase b.cpu := by
  rw [workspace_address, workspace_address, same.stack]

theorem expansion_public {base : Addr} {a b : Invocation base} (same : SamePublic a b)
    {s t : State} {left right : List InstructionObservation} (x : ExpansionTrace a s left) (y : ExpansionTrace b t right) :
    left = right := by
  have stack := workspace_public same
  have args : PublicRegisters [0#5, 1#5, 30#5] (scheduleCallee s) (scheduleCallee t) := by
    refine ⟨x.pc.trans y.pc.symm, x.stack.trans (stack.trans y.stack.symm), ?_⟩
    intro r kept
    simp only [List.mem_cons, List.not_mem_nil, or_false] at kept
    rcases kept with rfl | rfl | rfl
    · exact x.keyArg.trans ((same.registers .x0 (by simp)).trans y.keyArg.symm)
    · exact x.destination.trans (stack.trans y.destination.symm)
    · exact x.returns.trans y.returns.symm
  have agree := expand_call_public_trace a.key b.key args x.pc x.access y.access x.keyBytes y.keyBytes x.live y.live x.image y.image
  rw [x.visit, y.visit, stack, agree]

end Crypto.AES128GCMAE.ARM64
