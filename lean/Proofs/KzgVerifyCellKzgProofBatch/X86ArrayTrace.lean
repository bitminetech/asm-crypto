import Proofs.KzgVerifyCellKzgProofBatch.X86ArrayStages

set_option autoImplicit false
set_option maxRecDepth 54000
set_option maxHeartbeats 4800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Arrays

open Blocks (Context Path)
open X86
open Crypto.X86_64 (dataAccesses operandAccess)
open Crypto.HMACSHA256.X86_64 (rangeEvents rangeEvents_append localAccesses)
open Crypto.Poly1305.X86_64 (lea_word_effect leaWord loadWord)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Kzg.CellChallenge.X86_64 (storeQ store_effect)
open Crypto.Kzg.Challenge.X86_64 (move_q store_imm_q)
attribute [local irreducible] X86.step

private theorem strides_trace (s : Cpu) (live : s.ms = none) :
    rangeEvents strides s = BatchImages.X86_64.record s.rip strides
      [[],[⟨false,s.regs.get .rsp + 112#64,8⟩]] := by
  simp only [rangeEvents,BatchImages.X86_64.record,strides]
  simp (disch := first | exact live | rfl | decide) only [lea_word_effect]
  simp (config := {decide := true}) [localAccesses,dataAccesses,operandAccess,leaWord,loadWord,
    Ea.addr,Ea.offset,fromReg,Regs.get_set_ne,Size.bytes]

private theorem points_trace (s : Cpu) (live : s.ms = none) :
    rangeEvents points s = BatchImages.X86_64.record s.rip points
      [[⟨true,s.regs.get .rsp + 0#64,8⟩],[],[⟨true,s.regs.get .rsp + 8#64,8⟩],[],[⟨true,s.regs.get .rsp + 16#64,8⟩],[],[],[⟨true,s.regs.get .rsp + 24#64,8⟩],[],[⟨true,s.regs.get .rsp + 32#64,8⟩]] := by
  simp only [rangeEvents,BatchImages.X86_64.record,points,store]
  simp (disch := first | exact live | rfl | decide) only [store_effect,scaled_effect,step_imulr,times,advance_effect]
  simp (config := {decide := true}) [localAccesses,dataAccesses,operandAccess,scaled,advance,storeQ,
    Ea.addr,Ea.offset,Regs.get_set_ne,Size.bytes,BitVec.add_assoc]

private theorem scalars_trace (s : Cpu) (live : s.ms = none) :
    rangeEvents scalars s = BatchImages.X86_64.record s.rip scalars
      [[],[],[],[⟨true,s.regs.get .rsp + 40#64,8⟩],[],[],[],[⟨true,s.regs.get .rsp + 48#64,8⟩],[],[⟨true,s.regs.get .rsp + 56#64,8⟩],[],[⟨true,s.regs.get .rsp + 64#64,8⟩],[],[⟨true,s.regs.get .rsp + 72#64,8⟩]] := by
  simp only [rangeEvents,BatchImages.X86_64.record,scalars,store]
  simp (disch := first | exact live | rfl | decide) only [store_effect,advance_effect,copy,move_q,shift,step_shift_reg_nonzero]
  simp (config := {decide := true}) [localAccesses,dataAccesses,operandAccess,advance,storeQ,
    Ea.addr,Ea.offset,Regs.get_set_ne,Size.bytes,BitVec.add_assoc]

private theorem finish_trace (s : Cpu) (live : s.ms = none) :
    rangeEvents finish s = BatchImages.X86_64.record s.rip finish
      [[],[],[⟨true,s.regs.get .rsp + 80#64,8⟩],[⟨true,s.regs.get .rsp + 104#64,8⟩],[⟨true,s.regs.get .rsp + 88#64,8⟩]] := by
  simp only [rangeEvents,BatchImages.X86_64.record,finish,store]
  simp (disch := first | exact live | rfl | decide) only [step_imulr,times,step_lea,store_effect,clear,fromReg,store_imm_q]
  simp (config := {decide := true}) [localAccesses,dataAccesses,operandAccess,storeQ,
    Ea.addr,Ea.offset,Regs.get_set_ne,Size.bytes,BitVec.add_assoc]

theorem splitEvents (s : Cpu) :
    events s = rangeEvents strides s ++ rangeEvents points (withStrides s) ++
      rangeEvents scalars (withPoints s) ++ rangeEvents finish (withScalars s) := by
  simp only [events,ops,rangeEvents_append,withScalars,withPoints,withStrides]
  rfl

attribute [local irreducible] withStrides withPoints withScalars

variable {c : Context} {l : Layout} {v : Input} {s t u w : Cpu}

theorem Start.trace (h : Start c l v u s) (g : Start c l v w t)
    (sp : s.regs.get .rsp = t.regs.get .rsp) : events s = events t := by
  have pc := h.passed.pc.trans g.passed.pc.symm
  rw [splitEvents,splitEvents,
    strides_trace s h.passed.kept.live,strides_trace t g.passed.kept.live,
    points_trace _ h.firstLive,points_trace _ g.firstLive,
    scalars_trace _ h.secondLive,scalars_trace _ g.secondLive,
    finish_trace _ (h.scalars.1.2.2.2.2.2.2.2.trans h.secondLive),finish_trace _ (g.scalars.1.2.2.2.2.2.2.2.trans g.secondLive)]
  rw [h.scalars.2.2.1,h.scalars.1.1,g.scalars.2.2.1,g.scalars.1.1,
    h.points.2.2.1,h.points.1.1,g.points.2.2.1,g.points.1.1,
    h.sizes.2.2.1,h.sizes.1.1,g.sizes.2.2.1,g.sizes.1.1,pc,sp]

theorem Start.paired (h : Start c l v u s) (g : Start c l v w t)
    (sp : s.regs.get .rsp = t.regs.get .rsp) :
    ∃ log, Path c s log (cpu s) ∧ Path c t log (cpu t) ∧ log.length = 31 :=
  ⟨_,h.path,(h.trace g sp).symm ▸ g.path,rfl⟩

#print axioms Start.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Arrays
